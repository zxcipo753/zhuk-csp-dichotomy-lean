import ZhukCSP.StrategyRankDescent
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ZhukCSP.Simplified

/-- Domain mass with one summand per variable, including variables with
identical domains. -/
noncomputable def reductionMass [Fintype V] [Fintype A] (D : Domains V A) : Nat :=
  ∑ v, (rawDomain D v).card

theorem reductionMass_eq_card [Fintype V] [Fintype A] (D : Domains V A) : reductionMass D = D.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (s := D) (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl; intro v _
  let g : A ↪ V × A := ⟨Prod.mk v,fun _ _ e => congrArg Prod.snd e⟩
  have eqn : (rawDomain D v).map g = D.filter (fun p => p.1 = v) := by
    ext ⟨u,a⟩; constructor
    · intro h; obtain ⟨x,hx,e⟩ := Finset.mem_map.mp h
      cases e; exact Finset.mem_filter.mpr ⟨mem_rawDomain.mp hx,rfl⟩
    · intro h
      have uv : u = v := (Finset.mem_filter.mp h).2
      subst u; exact Finset.mem_map.mpr ⟨a,mem_rawDomain.mpr (Finset.mem_filter.mp h).1,rfl⟩
  rw [← eqn,Finset.card_map]

/-- The variable map of a weakening is an embedding, so an omitted parent
value cannot be compensated by extra copies of another variable. -/
theorem weakening_mass_lt [Fintype V] [Fintype W] [Fintype A] {D : Domains V A} {E : Domains W A}
    (f : W ↪ V) (sub : ∀ w a, (w,a) ∈ E → (f w,a) ∈ D) {v a} (live : (v,a) ∈ D)
    (lost : ∀ w, f w = v → (w,a) ∉ E) : reductionMass E < reductionMass D := by
  let g := f.prodMap (Function.Embedding.refl A)
  have le : E.map g ⊆ D := by
    intro z hz; obtain ⟨⟨w,b⟩,hb,rfl⟩ := Finset.mem_map.mp hz; exact sub w b hb
  have miss : (v,a) ∉ E.map g := by
    intro hit; obtain ⟨⟨w,b⟩,hb,e⟩ := Finset.mem_map.mp hit
    have var : f w = v := congrArg Prod.fst e
    have val : b = a := congrArg Prod.snd e
    exact lost w var (val ▸ hb)
  have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨le,fun eqn => miss (eqn ▸ live)⟩)
  simpa only [reductionMass_eq_card,Finset.card_map] using lt

theorem proper_reduction_mass_lt [Fintype V] [Fintype A] {D E : Domains V A} (proper : E ⊂ D) :
    reductionMass E < reductionMass D := by
  simpa only [reductionMass_eq_card] using Finset.card_lt_card proper

theorem dropped_variable_mass_lt [Fintype V] [Fintype W] [Fintype A] {D : Domains V A} {E : Domains W A}
    (f : W ↪ V) (sub : ∀ w a, (w,a) ∈ E → (f w,a) ∈ D) {v} (dropped : v ∉ Set.range f)
    (inhabited : (rawDomain D v).Nonempty) : reductionMass E < reductionMass D := by
  obtain ⟨a,ha⟩ := inhabited
  exact weakening_mass_lt f sub (mem_rawDomain.mp ha) (fun w e => (dropped ⟨w,e⟩).elim)

/-- The safety assertion is proved first at the current mass. The structural
assertion may then use safety at the same mass, as in Case 1 of Theorem 41. -/
theorem two_part_induction {ι : Type*} (mass : ι → Nat) {safe structural : ι → Prop}
    (safety_step : ∀ i, (∀ j, mass j < mass i → safe j ∧ structural j) → safe i)
    (structure_step : ∀ i, (∀ j, mass j < mass i → safe j ∧ structural j) →
      (∀ j, mass j = mass i → safe j) → structural i) : ∀ i, safe i ∧ structural i := by
  suffices all : ∀ n, ∀ i, mass i = n → safe i ∧ structural i from fun i => all _ i rfl
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    have below (i : ι) (hi : mass i = n) (j : ι) (lt : mass j < mass i) :=
      ih (mass j) (hi ▸ lt) j rfl
    have ss (i : ι) (hi : mass i = n) := safety_step i (below i hi)
    intro i hi
    exact ⟨ss i hi,structure_step i (below i hi) (fun j hj => ss j (hj.trans hi))⟩

end ZhukCSP.Simplified
