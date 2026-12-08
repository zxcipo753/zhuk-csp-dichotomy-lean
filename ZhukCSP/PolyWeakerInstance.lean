import ZhukCSP.PolyFibreQueries

namespace ZhukCSP.PolyWeakening

open Search PolyIrreducibility

def pinAt (D : State n d) (z : Fin n × Fin d) := D.filter (fun x => x.1 ≠ z.1 ∨ x.2 = z.2)

theorem pinAt_spec (qs : Input n d) (D : State n d) (z : Fin n × Fin d) :
    Sat qs (pinAt D z) ↔ ∃ s, NetworkSolution (listNetwork qs) D s ∧ s z.1 = z.2 := by
  constructor
  · rintro ⟨s,hs,rows⟩
    exact ⟨s,⟨fun v => (Finset.mem_filter.mp (hs v)).1,rows⟩,
      (Finset.mem_filter.mp (hs z.1)).2.resolve_left (fun h => h rfl)⟩
  · rintro ⟨s,hs,eqn⟩
    refine ⟨s,⟨fun v => Finset.mem_filter.mpr ⟨hs.1 v,?_⟩,hs.2⟩⟩
    by_cases h : v = z.1
    · exact Or.inr ((congrArg s h).trans eqn)
    · exact Or.inl h

/-- Simultaneously weaken all rows, then query each variable-value pin in
that network. The returned domain is the union of its solution graphs. -/
def checkEvery (sub : Subsolver n d) (w : Op (Fin d) m) (qs : Input n d) (D : State n d) :=
  let relaxed := every w D qs
  D.filter (fun z => sub relaxed (pinAt D z))

theorem checkEvery_spec {sub : Subsolver n d} (w : Op (Fin d) m) (qs : Input n d) (D : State n d)
    (ok : ∀ z ∈ D, sub (every w D qs) (pinAt D z) = true ↔ Sat (every w D qs) (pinAt D z)) (v a) :
    (v,a) ∈ checkEvery sub w qs D ↔
      ∃ s, NetworkSolution (listNetwork (every w D qs)) D s ∧ s v = a := by
  constructor
  · intro h; obtain ⟨hd,yes⟩ := Finset.mem_filter.mp h
    exact (pinAt_spec ..).mp ((ok _ hd).mp yes)
  · rintro ⟨s,hs,rfl⟩
    exact Finset.mem_filter.mpr ⟨hs.1 v,(ok _ (hs.1 v)).mpr ((pinAt_spec ..).mpr ⟨s,hs,rfl⟩)⟩

theorem checkEvery_fixed {sub : Subsolver n d} (w : Op (Fin d) m) (qs : Input n d) (D : State n d)
    (ok : ∀ z ∈ D, sub (every w D qs) (pinAt D z) = true ↔ Sat (every w D qs) (pinAt D z)) :
    checkEvery sub w qs D = D ↔ SolutionsSubdirect (listNetwork (every w D qs)) D := by
  constructor
  · intro eqn v a ha; exact (checkEvery_spec w qs D ok v a).mp (eqn.ge ha)
  · intro all; apply Finset.Subset.antisymm (Finset.filter_subset ..)
    rintro ⟨v,a⟩ ha; exact (checkEvery_spec w qs D ok v a).mpr (all v a ha)

theorem checkEvery_keeps {sub : Subsolver n d} (w : Op (Fin d) m) (qs : Input n d) (D : State n d)
    (ok : ∀ z ∈ D, sub (every w D qs) (pinAt D z) = true ↔ Sat (every w D qs) (pinAt D z)) (s) :
    NetworkSolution (listNetwork qs) (checkEvery sub w qs D) s ↔ NetworkSolution (listNetwork qs) D s := by
  exact ⟨fun h => ⟨fun v => (Finset.mem_filter.mp (h.1 v)).1,h.2⟩,
    fun h => ⟨fun v => (checkEvery_spec w qs D ok v _).mpr ⟨s,every_solution h,rfl⟩,h.2⟩⟩

end ZhukCSP.PolyWeakening
