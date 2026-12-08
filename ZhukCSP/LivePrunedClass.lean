import ZhukCSP.PrunedClassSpectra
import ZhukCSP.CrucialOverlapConnectivity

namespace ZhukCSP.Simplified

variable {J V A Q : Type} [Fintype J] [Fintype A] [DecidableEq V] [DecidableEq A]
    {N : J → Table V A} {D : Domains V A}

/-- An isolated value survives pruning. Its singleton is already one-consistent. -/
theorem isolated_survives (v : V) (absent : ¬ Occurs N v) {a} (inside : (v,a) ∈ D) :
    (v,a) ∈ enforce N D := by
  apply (enforce_spec N D).2.2 {(v,a)} (Finset.singleton_subset_iff.mpr inside) _ (Finset.mem_singleton_self _)
  intro p hp r i e
  obtain rfl := Finset.mem_singleton.mp hp
  exact (absent ⟨r,i,e⟩).elim

/-- In the sole occurring component, survival at the anchor makes every
pruned fibre inhabited. Isolated variables keep their own values. -/
theorem live_pruned_class (one : OneConsistent N D) (live : ∀ v, ∃ a, (v,a) ∈ D)
    (nf : ¬ Fragmented N) (z : V) (key : A → Q) (q : Q)
    (hit : ∃ a, (z,a) ∈ enforce N (Synchronized.anchorBox D z key q)) :
    ∀ v, ∃ a, (v,a) ∈ enforce N (Synchronized.anchorBox D z key q) := by
  let E := Synchronized.anchorBox D z key q
  have spec := enforce_spec N E
  intro v
  by_cases vz : v = z
  · exact vz ▸ hit
  obtain ⟨b,db⟩ := live v
  have eb : (v,b) ∈ E := (Synchronized.mem_anchorBox z key _ _).mpr ⟨db,fun h => (vz h).elim⟩
  by_cases occ : Occurs N v
  · by_cases anchor : Occurs N z
    · obtain ⟨p⟩ := walk_of_not_fragmented nf anchor occ
      obtain ⟨a,ha⟩ := hit
      have propagate {u w : V} (path : Walk N u w) (hu : ∃ c, (u,c) ∈ enforce N E) :
          ∃ c, (w,c) ∈ enforce N E := by
        induction path with
        | nil => exact hu
        | step r i j _ ih =>
          obtain ⟨c,hc⟩ := ih
          obtain ⟨t,valid,_⟩ := spec.2.1 _ hc r i rfl
          exact ⟨t j,valid.2.1 j⟩
      exact propagate p ⟨a,ha⟩
    · have unchanged : OneConsistent N E := by
        rintro ⟨w,c⟩ h r i e
        obtain ⟨s,hs,eqn⟩ := one _ ((Synchronized.mem_anchorBox z key _ _).mp h).1 r i e
        exact ⟨s,⟨hs.1,fun j => (Synchronized.mem_anchorBox z key _ _).mpr
          ⟨hs.2.1 j,fun h => (anchor ⟨r,j,h⟩).elim⟩,hs.2.2⟩,eqn⟩
      exact ⟨b,spec.2.2 E (Finset.Subset.refl _) unchanged eb⟩
  · exact ⟨b,isolated_survives v occ eb⟩

end ZhukCSP.Simplified
