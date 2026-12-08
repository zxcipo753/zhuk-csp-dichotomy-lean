import ZhukCSP.PolyNonlinearEntry
import ZhukCSP.PolyParameterBasis

namespace ZhukCSP.PolyLaws.Parameters

open Search PolyIrreducibility

variable {w : Op (Fin d) m} {D : State n d}

/-- Restrict every variable to the inverse image of the specified quotient
point. Deciding this restricted network is the full-tuple membership query. -/
def pin (P : PolyLaws.Parameters w D) (t : PolyMixed.Space P.p P.dim) : State n d :=
  D.filter (fun z => if h : z ∈ D then
    ∀ i, (P.chart z.1).read ⟨z.2,h⟩ i = P.eval t z.1 i else False)

theorem mem_pin (P : PolyLaws.Parameters w D) (t) (v) (a) : (v,a) ∈ P.pin t ↔
    ∃ h : (v,a) ∈ D, (P.chart v).read ⟨a,h⟩ = P.eval t v := by
  unfold pin
  by_cases h : (v,a) ∈ D
  · simp [h,funext_iff]
  · simp [h]

theorem pin_iff (P : PolyLaws.Parameters w D) (qs : Input n d) (t) :
    Sat qs (P.pin t) ↔ P.Lifts qs t := by
  constructor
  · rintro ⟨y,hy,rows⟩
    have h v := (P.mem_pin t v (y v)).mp (hy v)
    exact ⟨fun v => ⟨y v,(h v).choose⟩,rows,fun v => (h v).choose_spec⟩
  · rintro ⟨y,rows,eqn⟩
    exact ⟨y.values,fun v => (P.mem_pin t v _).mpr ⟨(y v).property,eqn v⟩,rows⟩

theorem pin_smaller (P : PolyLaws.Parameters w D) (t) (v)
    (proper : ∃ a b, ¬ (PolyLinear.intersection (domainOp P.closed v)).r a b) :
    (fibre (P.pin t) v).card < (fibre D v).card := by
  obtain ⟨a,b,apart⟩ := proper
  apply Finset.card_lt_card; apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((P.mem_pin t v z).mp (Finset.mem_filter.mp hz).2).choose⟩,fun eqn => ?_⟩
  have all (c : DomainAt D v) : (P.chart v).read c = P.eval t v := by
    have mem := eqn.ge (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c.property⟩ : c.val ∈ fibre D v)
    exact ((P.mem_pin t v _).mp (Finset.mem_filter.mp mem).2).choose_spec
  exact apart ((P.minimal v a b).mp ((all a).trans (all b).symm))

def test (P : PolyLaws.Parameters w D) (sub : Subsolver n d) (qs : Input n d) (t) :=
  sub qs (P.pin t)

theorem test_spec (P : PolyLaws.Parameters w D) (qs : Input n d) (sub : Subsolver n d)
    (correct : ∀ t, sub qs (P.pin t) = true ↔ Sat qs (P.pin t)) (x) :
    P.test sub qs x = true ↔ P.Lifts qs x :=
  (correct x).trans (P.pin_iff qs x)

/-- At a linked weakening satisfying the 5.7 premises, only recursive
full-fibre decisions are needed to choose the characteristic and recover
the entire cut. An empty result certifies that no parameter lifts. -/
theorem learned_cut {w : Op (Fin d) m} (law : LinearWeakeningLaw w) {D : State n d}
    (P : PolyLaws.Parameters w D) (qs : Input n d) (h : PolyLaws.Premises P qs)
    (sub : Subsolver n d) (correct : ∀ t, sub qs (P.pin t) = true ↔ Sat qs (P.pin t))
    (t) (miss : P.test sub qs t = false) :
    let _ : ∀ i, Fact (P.p i).Prime := fun i => ⟨P.prime i⟩
    match PolyMixed.discover (P.test sub qs) t with
    | none => ∀ x, ¬ P.Lifts qs x
    | some row => ∀ x, PolyMixed.Accepts row x ↔ P.Lifts qs x := by
  let _ : ∀ i, Fact (P.p i).Prime := fun i => ⟨P.prime i⟩
  have sp := P.test_spec qs sub correct
  have result := PolyMixed.discover_spec P.distinct (P.test sub qs) t miss (by
    rcases law.fibres P qs h with empty | full | ⟨q,hq,f,c,onto,eqn⟩
    · exact Or.inl (fun x => Bool.eq_false_iff.mpr (fun hit => empty x ((sp x).mp hit)))
    · have hit := (sp t).mpr (full t); simp [miss] at hit
    · exact Or.inr ⟨q,hq,f,c,onto,fun x => (sp x).trans (eqn x)⟩)
  dsimp only
  cases eqn : PolyMixed.discover (P.test sub qs) t with
  | none =>
    rw [eqn] at result
    exact fun x lift => by have a := (sp x).mpr lift; simp [result x] at a
  | some row =>
    rw [eqn] at result
    exact fun x => (result x).trans (sp x)

end ZhukCSP.PolyLaws.Parameters
