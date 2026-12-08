import ZhukCSP.FiniteStrongBoxes

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} {B C D : Subalg X} {T : DividingType}

/-- An arbitrary finite family permits repeated or vacuous pins. Removing
precisely the parents gives the strict family required by MultiStep. -/
theorem multi_of_weak_family {I : Type} [Finite I] (U : I → Subalg X)
    (step : ∀ i, U i = B ∨ Step (.factor T) (U i) B)
    (mem : ∀ x, x ∈ C.elts ↔ x ∈ B.elts ∧ ∀ i, x ∈ (U i).elts) : MultiStep T C B := by
  classical
  let J := {i // U i ≠ B}
  let _ := Fintype.ofFinite J
  let e := Fintype.equivFin J
  refine ⟨_,fun j => U (e.symm j).val,fun j => (step _).resolve_left (e.symm j).property,fun x => ?_⟩
  rw [mem]; refine and_congr_right (fun hx => ⟨fun h j => h _,fun h i => ?_⟩)
  by_cases same : U i = B
  · exact same.symm ▸ hx
  · simpa only [Equiv.symm_apply_apply] using h (e ⟨i,same⟩)

theorem MultiStep.strong_root [Nonempty X] (step : MultiStep T C B) (b : Strong B (Subalg.full X)) :
    Strong C (Subalg.full X) := by
  obtain ⟨n,U,st,mem⟩ := step
  let P (j : Option (Fin n)) := j.elim B U
  have ok : ∀ i, Strong (P i) (Subalg.full X)
    | none => b
    | some i => .cons (st i) b
  have members (x) : x ∈ C.elts ↔ ∀ i, x ∈ (P i).elts := by
    rw [mem]; exact ⟨fun h i => i.casesOn h.1 h.2,fun h => ⟨h none,fun i => h (some i)⟩⟩
  obtain ⟨a,ha⟩ := C.live
  have live := (members a).mp ha
  have eqn : C = Subalg.familyMeet P ⟨a,live⟩ := Subalg.ext (Set.ext members)
  exact eqn.symm ▸ strong_family_meet P ok ⟨a,live⟩

/-- Trace the entire MT family while keeping T on every surviving proper pin. -/
theorem multi_step_on_meet [Nonempty X] (d : Strong D (Subalg.full X)) (b : Strong B (Subalg.full X))
    (multi : MultiStep T C B) (live : (D.elts ∩ C.elts).Nonempty) :
    ∃ par, MultiStep T (D.meet C live) (D.meet B par) := by
  classical
  obtain ⟨n,U,edges,mem⟩ := multi
  obtain ⟨a,da,ca⟩ := live
  have p := (mem a).mp ca
  let par : (D.elts ∩ B.elts).Nonempty := ⟨a,da,p.1⟩
  let V (j : Fin n) := D.meet (U j) ⟨a,da,p.2 j⟩
  refine ⟨par,multi_of_weak_family V (fun j => ?_) (fun x => ?_)⟩
  · obtain ⟨σ,st⟩ := edges j
    exact (strong_meet_step d b st ⟨a,da,p.2 j⟩).imp id (fun e => ⟨σ,e⟩)
  · change (x ∈ D.elts ∧ x ∈ C.elts) ↔ (x ∈ D.elts ∧ x ∈ B.elts) ∧ ∀ j, x ∈ D.elts ∧ x ∈ (U j).elts
    rw [mem]; exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,fun j => ⟨h.1,h.2.2 j⟩⟩,
      fun h => ⟨h.1.1,h.1.2,fun j => (h.2 j).2⟩⟩

/-- Flatten finitely many intersections with the same parent. -/
theorem multi_family {I : Type} [Finite I] (U : I → Subalg X) (st : ∀ i, MultiStep T (U i) B)
    (mem : ∀ x, x ∈ C.elts ↔ x ∈ B.elts ∧ ∀ i, x ∈ (U i).elts) : MultiStep T C B := by
  classical
  choose n F edge eqn using st
  apply multi_of_weak_family (fun j : Σ i, Fin (n i) => F j.1 j.2) (fun j => Or.inr (edge _ _))
  intro x; rw [mem]; refine and_congr_right (fun bx => ⟨?_,?_⟩)
  · intro h j; exact ((eqn j.1 x).mp (h j.1)).2 j.2
  · intro h i; exact (eqn i x).mpr ⟨bx,fun j => h ⟨i,j⟩⟩

/-- Corollary 18(m), with arbitrary mixed strong parents and any of L, PC or D. -/
theorem subdirect_multi_box [Nonempty X] {I : Type} [Fintype I] {Y : I → StrategyCarrier m}
    [∀ i, Nonempty (Y i)] {f : ∀ i, X → Y i} (hom : ∀ i, X.Hom (Y i) (f i))
    (onto : ∀ i, Function.Surjective (f i)) {P U : ∀ i, Subalg (Y i)}
    (base : ∀ i, Strong (P i) (Subalg.full (Y i))) (step : ∀ i, MultiStep T (U i) (P i))
    (hit : ∃ x, ∀ i, f i x ∈ (U i).elts) :
    ∃ old, Strong (subdirectBox P hom onto old) (Subalg.full X) ∧
      MultiStep T (subdirectBox U hom onto hit) (subdirectBox P hom onto old) := by
  obtain ⟨a,ha⟩ := hit
  have sub (i) : (U i).elts ⊆ (P i).elts := by
    obtain ⟨_,_,_,mem⟩ := step i
    exact fun x hx => ((mem x).mp hx).1
  let old : ∃ x, ∀ i, f i x ∈ (P i).elts := ⟨a,fun i => sub i (ha i)⟩
  let W := subdirectBox P hom onto old
  have root : Strong W (Subalg.full X) :=
    strong_family_meet _ (fun i => strong_pull (hom i) (onto i) (base i)) old
  let Q (i : I) := (P i).preimage (hom i) (onto i)
  let E (i : I) := (U i).preimage (hom i) (onto i)
  let V (i : I) := W.meet (E i) ⟨a,fun j => sub j (ha j),ha i⟩
  have st (i) : MultiStep T (V i) W := by
    obtain ⟨par,h⟩ := multi_step_on_meet root (strong_pull (hom i) (onto i) (base i))
      (multi_pull (hom i) (onto i) (step i)) (show (W.elts ∩ (E i).elts).Nonempty from (V i).live)
    have same : W.meet (Q i) par = W := Subalg.ext (Set.inter_eq_left.mpr (fun _ hw => hw i))
    rw [same] at h; exact h
  refine ⟨old,root,multi_family V st (fun x => ?_)⟩
  exact ⟨fun hx => ⟨fun i => sub i (hx i),fun i => ⟨fun j => sub j (hx j),hx i⟩⟩,fun hx i => (hx.2 i).2⟩

end ZhukCSP.Simplified

