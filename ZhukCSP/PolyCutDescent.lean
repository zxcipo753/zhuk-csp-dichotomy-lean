import ZhukCSP.PolyPartialSearch

namespace ZhukCSP.PolyPreprocess

open Search

def NonlinearDomains [Finite A] (w : Op A m) :=
  ∀ D : Finset A, IsSubuniverse (singleAlg w) (D : Set A) → 1 < D.card →
    ∃ c, Eligible w D c ∧ c.kind ≠ .affine

theorem fibre_closed {w : Op (Fin d) m} {D : State n d} (dom : DomainsClosed (fun _ => w) D) (v) :
    IsSubuniverse (singleAlg w) (fibre D v : Set (Fin d)) := fun _ x h =>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,dom v x (fun j => (Finset.mem_filter.mp (h j)).2)⟩

theorem pick_live {w : Op (Fin d) m} {D : State n d} {tab} (good : ValidTable w tab)
    (allNL : NonlinearDomains w) (dom : DomainsClosed (fun _ => w) D)
    {v} (large : 1 < (fibre D v).card) : ∃ c, pick D tab = some c := by
  obtain ⟨b,hb,nonlin⟩ := allNL _ (fibre_closed dom v) large
  obtain ⟨a,ha⟩ := good.2 _ (fibre_closed dom v) large
  have cmp := (good.1 _ _ ha).2 b hb
  have low : priority a.kind ≤ 2 := by
    apply cmp.trans; cases h : b.kind <;> simp_all [priority]
  let c : Candidate n d := ⟨v,a⟩
  have mem : c ∈ preferred D tab := preferred_mem.mpr ((listed ..).mpr ha)
  unfold pick; dsimp only
  cases e : (preferred D tab).find? (fun z => decide (priority z.cut.kind < 2)) with
  | some _ => exact ⟨_,rfl⟩
  | none =>
    change ∃ _, (preferred D tab).find? (fun z => decide (z.cut.kind = .pc)) = some _
    have high := List.find?_eq_none.mp e c mem
    have pc : a.kind = .pc := by
      change ¬ decide (priority a.kind < 2) = true at high
      cases h : a.kind <;> simp_all [priority]
    cases e' : (preferred D tab).find? (fun z => decide (z.cut.kind = .pc)) with
    | some _ => exact ⟨_,rfl⟩
    | none =>
      have no := List.find?_eq_none.mp e' c mem
      exact (no (decide_eq_true pc)).elim

theorem realized_closed [Finite A] {w : Op A m} (hw : Idempotent w) {k : CutKind} {U : Set A}
    (h : k.realizes w U) : IsSubuniverse (singleAlg w) U := by
  cases k with
  | binary => exact h.2.2.1
  | central => exact h.absorbs.choose_spec.2.2.1
  | pc =>
    obtain ⟨B,_,_,u,f,b,onto,hom,_,rfl⟩ := h
    intro s x hx
    obtain ⟨a,ha⟩ := onto b
    calc
      f (w x) = u (f ∘ x) := hom s x
      _ = u (f ∘ (fun _ => a)) := congrArg u (funext (fun j => (hx j).trans ha.symm))
      _ = b := ((hom s _).symm.trans (congrArg f (hw a))).trans ha
  | affine =>
    obtain ⟨p,_,f,b,onto,hom,rfl⟩ := h
    intro s x hx
    obtain ⟨a,ha⟩ := onto b
    exact (hom s x).trans ((congrArg (sumOp m) (funext (fun j => (hx j).trans ha.symm))).trans
      (((hom s (fun _ => a)).symm.trans (congrArg f (hw a))).trans ha))

theorem shrink_closed {w : Op (Fin d) m} {D : State n d} {tab} {c : Candidate n d}
    (good : ValidTable w tab) (hw : SpecialWNU w) (dom : DomainsClosed (fun _ => w) D)
    (sel : pick D tab = some c) :
    DomainsClosed (fun _ => w) (side D c.move true) ∧ (side D c.move true).card < D.card := by
  obtain ⟨⟨⟨cl,real⟩,ne,proper⟩,_⟩ := good.1 _ _ (picked sel).1
  constructor
  · intro v x hx
    have h j := Finset.mem_filter.mp (hx j)
    refine Finset.mem_filter.mpr ⟨dom _ _ (fun j => (h j).1),?_⟩
    by_cases e : v = c.v
    · subst v; right
      let y j : ↥(fibre D c.v) := ⟨x j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h j).1⟩⟩
      apply decide_eq_true
      exact realized_closed (special_wnu_subOp hw cl).1.2.1 real () y
        (fun j => of_decide_eq_true ((h j).2.resolve_left (fun f => f rfl)))
    · exact Or.inl e
  · apply side_card_lt
    obtain ⟨a,ha⟩ := ne
    obtain ⟨b,hb,miss⟩ := Finset.exists_of_ssubset proper
    exact ⟨⟨a,(Finset.mem_filter.mp (proper.subset ha)).2,ha⟩,
      ⟨b,(Finset.mem_filter.mp hb).2,miss⟩⟩

end ZhukCSP.PolyPreprocess
