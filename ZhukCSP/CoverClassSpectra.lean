import ZhukCSP.MinimalCoverStages
import ZhukCSP.Theorem42PrimeBranch

namespace ZhukCSP.Simplified

/-- A finite expanded covering with its compatibility proof on the
algebras transported from the parent variables. -/
structure CompatibleCover [Fintype A] (net : J → Table V A) (S : StrategyStage V A m) where
  Vars : Type
  Rows : Type
  finiteVars : Finite Vars
  finiteRows : Finite Rows
  child : Rows → Table Vars A
  domains : Domains Vars A
  map : ExpandedCover net S.domains child domains
  closed : ∀ r, (child r).CompatibleOn domains (map.stage (S := S)).op

namespace CompatibleCover

variable {J : Type} [Fintype A] {net : J → Table V A} {S : StrategyStage V A m}

def identity [Finite V] [Finite J] (cl : ∀ r, (net r).CompatibleOn S.domains S.op) : CompatibleCover net S where
  Vars := V
  Rows := J
  finiteVars := inferInstance
  finiteRows := inferInstance
  child := net
  domains := S.domains
  map := { parent := id
           domain := fun _ _ => Iff.rfl
           row := fun r => .weak r id (fun _ => rfl) (fun _ _ h => h) (fun _ h => h) }
  closed := cl

/-- All copies of u in the covering must take their values in the same
chosen class. The class projection is unrestricted when u has no children. -/
def spectrum (K : CompatibleCover net S) (u : V) (key : A → Q) : Set Q :=
  {q | ∃ s, NetworkSolution K.child K.domains s ∧ ∀ v, K.map.parent v = u → key (s v) = q}

theorem identity_spectrum [Finite V] [Finite J] (cl : ∀ r, (net r).CompatibleOn S.domains S.op)
    (u : V) (key : A → Q) (q : Q) :
    q ∈ (identity cl).spectrum u key ↔ ∃ s, NetworkSolution net S.domains s ∧ key (s u) = q :=
  ⟨fun ⟨s,sol,h⟩ => ⟨s,sol,h u rfl⟩,fun ⟨s,sol,e⟩ => ⟨s,sol,fun v (h : v = u) => h ▸ e⟩⟩

theorem spectrum_mono (K L : CompatibleCover net S)
    (cover : ExpandedCover K.child K.domains L.child L.domains)
    (parents : ∀ v, K.map.parent (cover.parent v) = L.map.parent v) (u : V) (key : A → Q) :
    K.spectrum u key ⊆ L.spectrum u key := by
  rintro q ⟨s,sol,pins⟩
  exact ⟨s ∘ cover.parent,cover.solution sol,fun v e => pins _ ((parents v).trans e)⟩

/-- Finite choice in Theorem 42 ranges over genuinely compatible expanded
coverings, even though their numbers of variables are unbounded. An
enlargement acquiring any missing class necessarily covers every class. -/
theorem maximal_spectrum [Finite Q] (u : V) (key : A → Q) (K : CompatibleCover net S)
    (proper : K.spectrum u key ≠ Set.univ) :
    ∃ L : CompatibleCover net S, K.spectrum u key ⊆ L.spectrum u key ∧ L.spectrum u key ≠ Set.univ ∧
      ∀ N : CompatibleCover net S, L.spectrum u key ⊆ N.spectrum u key →
        (∃ q ∈ N.spectrum u key, q ∉ L.spectrum u key) → N.spectrum u key = Set.univ := by
  let P (U : Set Q) := U ≠ Set.univ ∧ ∃ T : CompatibleCover net S, T.spectrum u key = U
  obtain ⟨U,sub,maximal⟩ := Finite.exists_le_maximal (show P (K.spectrum u key) from ⟨proper,K,rfl⟩)
  obtain ⟨L,eqn⟩ := maximal.1.2
  refine ⟨L,eqn ▸ sub,eqn ▸ maximal.1.1,fun N inc ⟨q,hq,out⟩ => ?_⟩
  by_contra np
  have small := maximal.2 (show P (N.spectrum u key) from ⟨np,N,rfl⟩) (eqn ▸ inc)
  exact out (eqn ▸ small hq)

end CompatibleCover
end ZhukCSP.Simplified
