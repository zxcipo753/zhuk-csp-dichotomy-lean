import ZhukCSP.CrucialCoverOrigins

namespace ZhukCSP

/-- A failed assignment violating at most the parent row `r` distinguishes
a column of that row in the child. This holds for every valid replacement
tuple and even when the columns of the parent scope repeat. -/
theorem ExpandedCover.detects_change {net : J → Table V A} {D : Domains V A}
    {child : K → Table W A} {G : Domains W A} (F : ExpandedCover net D child G)
    {r : J} {x : V → A} (inside : InDomain x D)
    (rest : ∀ j, j ≠ r → (net j).Satisfied x)
    (fail : ¬ ∀ k, (child k).Satisfied (x ∘ F.parent)) {y} (good : (net r).Valid D y) :
    ∃ (k : K) (j : Fin (child k).arity) (i : Fin (net r).arity),
      F.parent ((child k).scope j) = (net r).scope i ∧ x ((net r).scope i) ≠ y i := by
  classical
  by_contra none
  apply fail
  intro k
  change (x ∘ F.parent) ∘ (child k).scope ∈ (child k).rows
  cases F.row k with
  | diagonal v sc rows =>
    have eqn : (x ∘ F.parent) ∘ (child k).scope = fun _ => x v := funext (fun j => congrArg x (sc j))
    rw [eqn]; exact (rows _ (inside v)).1
  | weak s cols sc _ rows =>
    by_cases e : s = r
    · subst s
      have eqn : (x ∘ F.parent) ∘ (child k).scope = y ∘ cols := by
        funext j
        exact (congrArg x (sc j)).trans (Classical.byContradiction fun ne => none ⟨k,j,cols j,sc j,ne⟩)
      rw [eqn]; exact (rows _ good).1
    · have valid : (net s).Valid D (x ∘ (net s).scope) :=
        ⟨rest s e,fun _ => inside _,fun _ _ h => congrArg x h⟩
      have eqn : (x ∘ F.parent) ∘ (child k).scope = (x ∘ (net s).scope) ∘ cols :=
        funext (fun j => congrArg x (sc j))
      rw [eqn]; exact (rows _ valid).1

/-- Testing a copied row on an unsplit assignment reads its original
constraint, its compatible cover, or the diagonal of a posted link. -/
def CopyRow.diagonalTest {S : Set V} {D : Domains V A} (net : J → Table V A)
    (w : ∀ v, Op (DomainAt D v) m) (x : DomainAssignment D) : CopyRow J S D → Prop
  | .original r _ => (net r).Satisfied x.values
  | .shadow r _ => (net r).view x ∈ relationCover
      (singleAlg (piOp fun i => w ((net r).scope i))) ((net r).typedRows D)
  | .link .. => True

theorem CopyRow.satisfied_diagonal [Finite V] [Fintype A] {S : Set V} {D : Domains V A}
    (net : J → Table V A) (w : ∀ v, Op (DomainAt D v) m) (x : DomainAssignment D)
    (row : CopyRow J S D) (h : row.diagonalTest net w x) :
    (row.table net w).Satisfied (x.values ∘ copyParent S) := by
  cases row with
  | original r b =>
    have eqn : (x.values ∘ copyParent S) ∘ (copySide S b ∘ (net r).scope) = x.values ∘ (net r).scope :=
      funext (fun i => congrArg x.values (copyParent_side ..))
    exact (congrArg (fun z => z ∈ (net r).rows) eqn).mpr h
  | shadow r b =>
    have eqn : (x.values ∘ copyParent S) ∘ (copySide S b ∘ (net r).scope) = x.values ∘ (net r).scope :=
      funext (fun i => congrArg x.values (copyParent_side ..))
    exact (congrArg (fun z => z ∈ ((net r).cover w).rows) eqn).mpr (((net r).mem_onScope _ _).mpr h)
  | link v R refl =>
    exact (link_iff w v R refl _).mpr ⟨x v,x v,rfl,rfl,refl _⟩

end ZhukCSP
