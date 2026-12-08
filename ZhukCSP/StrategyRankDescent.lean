import ZhukCSP.DomainRank
import Mathlib.Data.Finset.Max

namespace ZhukCSP

/-- The raw finite carrier at a variable, in the representation used for
the set of different domain shapes. -/
noncomputable def rawDomain [Fintype A] (D : Domains V A) (v : V) : Finset A := by
  classical exact Finset.univ.filter (fun a => (v,a) ∈ D)

theorem mem_rawDomain [Fintype A] {D : Domains V A} {v a} : a ∈ rawDomain D v ↔ (v,a) ∈ D := by
  classical simp [rawDomain]

/-- A proper reduction decreases the rank when every copy of a changed
old domain also shrinks. Different copies may choose different blocks.
The maximum is taken only among changed parent domains. -/
theorem shapeRank_strict_of_shared_drop [Fintype V] [Fintype A] {D E : Domains V A}
    (proper : E ⊂ D)
    (copies : ∀ v z, rawDomain D v = rawDomain D z → rawDomain E v ≠ rawDomain D v →
      rawDomain E z ≠ rawDomain D z) :
    shapeRank (domainShapes E) < shapeRank (domainShapes D) := by
  classical
  let changed := Finset.univ.filter (fun v => rawDomain E v ≠ rawDomain D v)
  have mem (v) : v ∈ changed ↔ rawDomain E v ≠ rawDomain D v := by simp [changed]
  have le (v) : rawDomain E v ⊆ rawDomain D v := fun _ h => mem_rawDomain.mpr (proper.subset (mem_rawDomain.mp h))
  have ne : changed.Nonempty := by
    obtain ⟨⟨v,a⟩,old,new'⟩ := Finset.exists_of_ssubset proper
    exact ⟨v,(mem v).mpr (fun e => new' (mem_rawDomain.mp (e ▸ mem_rawDomain.mpr old)))⟩
  obtain ⟨u,hu,large⟩ := changed.exists_max_image (fun v => (rawDomain D v).card) ne
  have lt (v) (h : v ∈ changed) := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨le v,(mem v).mp h⟩)
  have old (v) : rawDomain D v ∈ domainShapes D := Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩
  apply shapeRank_drop (old u)
  · intro h; obtain ⟨v,_,e⟩ := Finset.mem_image.mp h
    change rawDomain E v = rawDomain D u at e
    by_cases hv : v ∈ changed
    · exact (Nat.not_lt_of_ge (large v hv)) (e ▸ lt v hv)
    · have same := Classical.not_not.mp (fun k => hv ((mem v).mpr k))
      exact hv ((mem v).mpr (copies u v (e.symm.trans same) ((mem u).mp hu)))
  · intro Q h new'
    obtain ⟨v,_,e⟩ := Finset.mem_image.mp h
    change rawDomain E v = Q at e
    have hv : v ∈ changed := (mem v).mpr (fun k => new' ((k.symm.trans e) ▸ old v))
    exact e ▸ (lt v hv).trans_le (large v hv)

end ZhukCSP
