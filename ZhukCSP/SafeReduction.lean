import ZhukCSP.Consistency
import ZhukCSP.Central
import Mathlib.Tactic.FinCases

namespace ZhukCSP

def Occurs (net : J → Table V A) (v : V) := ∃ r i, (net r).scope i = v

def Fragmented (net : J → Table V A) := ∃ U : Set V,
  (∃ x ∈ U, Occurs net x) ∧ (∃ y ∉ U, Occurs net y) ∧
  ∀ r, (∀ i, (net r).scope i ∈ U) ∨ (∀ i, (net r).scope i ∉ U)

def InstanceLinked (net : J → Table V A) (D : Domains V A) :=
  ∀ v, Occurs net v → ∀ a b, (v,a) ∈ D → (v,b) ∈ D → ConnectedValues net D (v,a) (v,b)

def SolutionsSubdirect (net : J → Table V A) (D : Domains V A) :=
  ∀ v a, (v,a) ∈ D → ∃ s, NetworkSolution net D s ∧ s v = a

/-- The projected variables embed in the original variables with unchanged domains.
Each projected constraint selects columns of a single old constraint. Valid tuples
include the equality constraints inherent in repeated occurrences of a variable. -/
def ProjectedInstance (net : J → Table V A) (D : Domains V A) (net' : L → Table W A)
    (E : Domains W A) := ∃ f : W ↪ V, (∀ v a, (v,a) ∈ E ↔ (f v,a) ∈ D) ∧
  ∀ l, ∃ (r : J) (cols : Fin (net' l).arity → Fin (net r).arity),
    (∀ i, f ((net' l).scope i) = (net r).scope (cols i)) ∧
    ∀ t, (net' l).Valid E t ↔ ∃ u, (net r).Valid D u ∧ t = u ∘ cols

def Irreducible (net : J → Table V A) (D : Domains V A) :=
  ∀ (W L : Type) [Fintype W] [Fintype L] (net' : L → Table W A) (E : Domains W A),
    ProjectedInstance net D net' E → Fragmented net' ∨ InstanceLinked net' E ∨ SolutionsSubdirect net' E

theorem projected_refl (net : J → Table V A) (D : Domains V A) : ProjectedInstance net D net D := by
  refine ⟨Function.Embedding.refl _,fun _ _ => Iff.rfl,fun r => ⟨r,id,fun _ => rfl,?_⟩⟩
  intro t; exact ⟨fun h => ⟨t,h,rfl⟩,fun ⟨_,h,rfl⟩ => h⟩

noncomputable def restrictDomains (D : Domains V A) (C : V → Set A) : Domains V A := by
  classical exact D.filter (fun p => p.2 ∈ C p.1)

theorem restrict_solution_iff {net : J → Table V A} {D : Domains V A} (C : V → Set A) (s : V → A) :
    NetworkSolution net (restrictDomains D C) s ↔ NetworkSolution net D s ∧ ∀ v, s v ∈ C v := by
  simp only [NetworkSolution,InDomain,restrictDomains,Finset.mem_filter]
  grind

/-- The nonfragmented, nonlinked case in the definition of irreducibility yields
a solution through every allowed value, in particular through one in a chosen center
or binary absorber. Other variables retain their entire domains. -/
theorem safe_nonlinked_pin [Fintype V] [Fintype J] {net : J → Table V A} {D : Domains V A}
    (hi : Irreducible net D) (hf : ¬ Fragmented net) (hl : ¬ InstanceLinked net D)
    (v : V) (C : Set A) (hne : ∃ a ∈ C, (v,a) ∈ D) :
    (∃ s, NetworkSolution net (restrictDomains D (fun u => {a | u = v → a ∈ C})) s) ↔
      ∃ s, NetworkSolution net D s := by
  constructor
  · rintro ⟨s,hs⟩; exact ⟨s,((restrict_solution_iff _ _).mp hs).1⟩
  · intro _
    obtain ⟨a,ha,hd⟩ := hne
    have sub := ((hi V J net D (projected_refl net D)).resolve_left hf).resolve_left hl
    obtain ⟨s,hs,eqn⟩ := sub v a hd
    exact ⟨s,(restrict_solution_iff _ _).mpr ⟨hs,by intro u e; subst u; rwa [eqn]⟩⟩

/-- Binary absorbing coordinates can be met simultaneously inside a nonempty
subdirect relation. Each step combines two relation tuples with the common binary term. -/
theorem binary_absorbing_box {I : Type} [Fintype I] {A : I → Type}
    (M : ∀ i, Alg S (A i)) (C : ∀ i, Set (A i)) (R : Set ((i : I) → A i))
    (D : ∀ i, Set (A i)) (ne : R.Nonempty) (dom : ∀ x ∈ R, ∀ i, x i ∈ D i)
    (hit : ∀ i, ∃ y ∈ R, y i ∈ C i)
    (closed : ∀ s (x : Fin (S.ar s) → (i : I) → A i), (∀ j, x j ∈ R) →
      (fun i => (M i).op s (fun j => x j i)) ∈ R)
    (t : Term S (Fin 2)) (ht : ∀ i, AbsorbsWith (M i) t (C i) (D i)) : ∃ x ∈ R, ∀ i, x i ∈ C i := by
  classical
  have terms {X : Type} (u : Term S X) (x : X → (i : I) → A i) (hx : ∀ j, x j ∈ R) :
      (fun i => u.eval (M i) (fun j => x j i)) ∈ R := by
    induction u with
    | var j => exact hx j
    | app s _ ih => exact closed s _ ih
  have step (F : Finset I) : ∃ x ∈ R, ∀ i ∈ F, x i ∈ C i := by
    induction F using Finset.induction_on with
    | empty => exact ne.imp (fun _ h => ⟨h,by simp⟩)
    | insert i F _ ih =>
      obtain ⟨x,hx,old⟩ := ih
      obtain ⟨y,hy,hy'⟩ := hit i
      let rows : Fin 2 → (j : I) → A j := ![x,y]
      have rowsMem (j : Fin 2) : rows j ∈ R := by fin_cases j <;> assumption
      refine ⟨_,terms t rows rowsMem,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · apply ht _ _ 0 (fun k => dom _ (rowsMem k) _)
        intro k hk; fin_cases k
        · exact (hk rfl).elim
        · exact hy'
      · apply ht _ _ 1 (fun k => dom _ (rowsMem k) _)
        intro k hk; fin_cases k
        · exact old _ hj
        · exact (hk rfl).elim
  obtain ⟨x,hx,h⟩ := step Finset.univ
  exact ⟨x,hx,fun i => h _ (Finset.mem_univ _)⟩

/-- A simultaneous satisfiability-preserving restriction for subdirect solution sets.
Different variables may use different basic operations of the common signature.
Compatibility is checked locally on the domains and the given constraint tables. -/
theorem safe_binary_subdirect [Fintype V] {net : J → Table V A} {D : Domains V A}
    (M : V → Alg S A) (C : V → Set A) (t : Term S (Fin 2))
    (dom : ∀ v, IsSubuniverse (M v) {a | (v,a) ∈ D})
    (tables : ∀ r s (y : Fin (S.ar s) → Tuple A (net r).arity), (∀ j, y j ∈ (net r).rows) →
      (fun i => (M ((net r).scope i)).op s (fun j => y j i)) ∈ (net r).rows)
    (ht : ∀ v, AbsorbsWith (M v) t (C v) {a | (v,a) ∈ D})
    (ne : ∀ v, ∃ a ∈ C v, (v,a) ∈ D) (sd : SolutionsSubdirect net D) :
    (∃ s, NetworkSolution net (restrictDomains D C) s) ↔ ∃ s, NetworkSolution net D s := by
  constructor
  · rintro ⟨s,hs⟩; exact ⟨s,((restrict_solution_iff _ _).mp hs).1⟩
  · intro sol
    obtain ⟨x,hx,hc⟩ := binary_absorbing_box M C {s | NetworkSolution net D s}
      (fun v => {a | (v,a) ∈ D}) sol (fun _ hx => hx.1) (fun v => by
        obtain ⟨a,ha,hd⟩ := ne v; obtain ⟨y,hy,he⟩ := sd v a hd; exact ⟨y,hy,he.symm ▸ ha⟩)
      (fun op x hx => ⟨fun v => dom v op _ (fun j => (hx j).1 v),
        fun r => tables r op (fun j => x j ∘ (net r).scope) (fun j => (hx j).2 r)⟩) t ht
    exact ⟨x,(restrict_solution_iff _ _).mpr ⟨hx,hc⟩⟩

/-- Branching on the value component of a root is exact for a walk-connected
network. This is the semantic step used by SolveNonlinked on its active component. -/
theorem linked_component_branches {net : J → Table V A} {D : Domains V A} (root : V)
    (connected : ∀ v, Nonempty (Walk net root v)) :
    (∃ s, NetworkSolution net D s) ↔ ∃ a, (root,a) ∈ D ∧
      ∃ s, NetworkSolution net (restrictDomains D (fun v => {b | ConnectedValues net D (root,a) (v,b)})) s := by
  constructor
  · rintro ⟨s,hs⟩; refine ⟨s root,hs.1 _,s,(restrict_solution_iff _ _).mpr ⟨hs,?_⟩⟩
    intro v; obtain ⟨p⟩ := connected v; exact ⟨p,p.solution_connects hs⟩
  · rintro ⟨_,_,s,hs⟩; exact ⟨s,((restrict_solution_iff _ _).mp hs).1⟩

end ZhukCSP
