import ZhukCSP.PolyCrucialWeakening

namespace ZhukCSP.PolyWeakening

open Search

def Upward {qs : Input n d} (P M : Finset (Clause qs)) := ∀ i U V,
  Sigma.mk i U ∈ M → Sigma.mk i V ∈ P → U ⊆ V → Sigma.mk i V ∈ M

theorem crucial_upward {qs : Input n d} (full : Finset (Clause qs) → Bool) (P : Finset (Clause qs)) :
    Upward P (crucial full P).1 := by
  apply FiniteDescent.invariant _ (drop_sub full) (Upward P)
  · intro X up
    unfold drop; dsimp only; split
    next => exact up
    next c eqn =>
      have hc := List.mem_of_mem_head? (show c ∈ (ordered (removable full X)).head? from eqn)
      have mem : c ∈ removable full X := by simpa [ordered] using hc
      have minc := of_decide_eq_true (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp mem).2).1
      intro i U V hU hV sub
      obtain ⟨ne,old⟩ := Finset.mem_erase.mp hU
      apply Finset.mem_erase.mpr; refine ⟨?_,up i U V old hV sub⟩
      rintro rfl
      exact minc U old (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => ne (congrArg (Sigma.mk i) e)⟩)
  · exact fun _ _ _ _ h _ => h

def frontier {qs : Input n d} (M : Finset (Clause qs)) :=
  (ordered (M.filter (fun c => minimal M c)))

def tableOf {qs : Input n d} (c : Clause qs) := withRows (qs.get c.1) c.2

theorem frontier_witness {qs : Input n d} (M : Finset (Clause qs)) (i U) (mem : Sigma.mk i U ∈ M) :
    ∃ V, Sigma.mk i V ∈ frontier M ∧ V ⊆ U := by
  classical
  let pred j := ∃ V : Finset (Tuple (Fin d) (qs.get i).arity), V.card = j ∧ Sigma.mk i V ∈ M ∧ V ⊆ U
  have ex : ∃ j, pred j := ⟨_,U,rfl,mem,Finset.Subset.refl _⟩
  obtain ⟨V,card,hV,sub⟩ := Nat.find_spec ex
  refine ⟨V,?_,sub⟩
  have minV : minimal M (Sigma.mk i V) = true := by
    apply decide_eq_true; intro W hW lt
    exact Nat.find_min ex ((Finset.card_lt_card lt).trans_le card.le) ⟨W,rfl,hW,lt.subset.trans sub⟩
  simpa [frontier,ordered] using (show Sigma.mk i V ∈ M.filter (fun c => minimal M c) from
    Finset.mem_filter.mpr ⟨hV,minV⟩)

theorem frontier_iff {qs : Input n d} (M : Finset (Clause qs)) (s : Fin n → Fin d) :
    (∀ c ∈ frontier M, holds s c) ↔ ∀ c ∈ M, holds s c := by
  constructor
  · rintro all ⟨i,U⟩ h
    obtain ⟨V,hV,sub⟩ := frontier_witness M i U h
    exact sub (all _ hV)
  · intro all c h; exact all c (Finset.mem_filter.mp (show c ∈ M.filter (fun c => minimal M c) by
      simpa [frontier,ordered] using h)).1

theorem pool_above {qs : Input n d} {w : Op (Fin d) m} {D : State n d}
    {c : Clause qs} (hc : c ∈ pool w D qs) {V}
    (relax : Strict w D (tableOf c) V) : Sigma.mk c.1 V ∈ pool w D qs ∧ c.2 ⊂ V := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hi
  let q := qs.get i
  have old (t) (ht : q.Valid D t) : t ∈ U := by
    rcases Finset.mem_insert.mp hU with rfl | h
    · exact Finset.mem_filter.mpr ⟨ht.1,ht⟩
    · exact ((all_supersets ..).mp h).2.1 t ht
  have dom t (ht : t ∈ U) : Coherent q D t := by
    rcases Finset.mem_insert.mp hU with rfl | h
    · exact (Finset.mem_filter.mp ht).2.2
    · exact ((all_supersets ..).mp h).1 t ht
  have le : U ⊆ V := fun t h => relax.2.1 t ⟨h,dom t h⟩
  obtain ⟨t,ht,miss⟩ := relax.2.2.1
  have strict : U ⊂ V := Finset.ssubset_iff_subset_ne.mpr ⟨le,fun e => miss (e.ge ht)⟩
  refine ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem ?_)⟩,strict⟩
  apply (all_supersets ..).mpr
  refine ⟨relax.1,fun z hz => le (old z hz),⟨t,ht,?_⟩,relax.2.2.2⟩
  exact fun h => miss (old t ⟨h,relax.1 _ ht⟩)

theorem weakened_frontier {qs : Input n d} {w : Op (Fin d) m} {D : State n d}
    {M : Finset (Clause qs)} (sub : M ⊆ pool w D qs) (up : Upward (pool w D qs) M)
    {c : Clause qs} (hc : c ∈ M) {s} (sat : ∀ z ∈ M.erase c, holds s z)
    {q} (hq : q ∈ alternatives w D (tableOf c)) : q.Satisfied s := by
  obtain ⟨V,mem,rfl⟩ := List.mem_map.mp hq
  have strict := (all_supersets ..).mp (show V ∈ supersets w D (tableOf c) by simpa [ordered] using mem)
  obtain ⟨above,lt⟩ := pool_above (sub hc) strict
  obtain ⟨i,U⟩ := c
  exact sat ⟨i,V⟩ (Finset.mem_erase.mpr ⟨fun e => lt.ne (eq_of_heq (Sigma.mk.inj_iff.mp e).2.symm),
    up _ _ _ hc above lt.subset⟩)

end ZhukCSP.PolyWeakening
