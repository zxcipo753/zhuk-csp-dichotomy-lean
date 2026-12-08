import ZhukCSP.SafeReduction

namespace ZhukCSP

/-- A row of an expanded covering is either a weakening of one parent
constraint on selected columns or a reflexive relation among copies of one
parent variable. Variable names of the two networks are independently typed. -/
inductive CoverRow (f : W → V) (net : J → Table V A) (D : Domains V A)
    (q : Table W A) (E : Domains W A) : Type
  | weak (r : J) (cols : Fin q.arity → Fin (net r).arity)
      (scope : ∀ i, f (q.scope i) = (net r).scope (cols i))
      (inj : ∀ i j, f (q.scope i) = f (q.scope j) → q.scope i = q.scope j)
      (rows : ∀ t, (net r).Valid D t → q.Valid E (t ∘ cols))
  | diagonal (v : V) (parent : ∀ i, f (q.scope i) = v)
      (rows : ∀ a, (v,a) ∈ D → q.Valid E (fun _ => a))

structure ExpandedCover (net : J → Table V A) (D : Domains V A) (child : K → Table W A)
    (E : Domains W A) where
  parent : W → V
  domain : ∀ v a, (v,a) ∈ E ↔ (parent v,a) ∈ D
  row : ∀ s, CoverRow parent net D (child s) E

/-- Weakening and parent identification are closed under nested expanded coverings. -/
def ExpandedCover.comp {net : J → Table V A} {D : Domains V A}
    {child : K → Table W A} {E : Domains W A} {grand : L → Table Z A} {H : Domains Z A}
    (F : ExpandedCover net D child E) (G : ExpandedCover child E grand H) :
    ExpandedCover net D grand H where
  parent := F.parent ∘ G.parent
  domain v a := (G.domain v a).trans (F.domain _ _)
  row l := by
    cases G.row l with
    | diagonal v sc row =>
      exact .diagonal (F.parent v) (fun i => congrArg F.parent (sc i))
        (fun a ha => row a ((F.domain v a).mpr ha))
    | weak k col sc inj row =>
      cases F.row k with
      | diagonal v sf rf =>
        exact .diagonal v (fun i => (congrArg F.parent (sc i)).trans (sf _))
          (fun a ha => row (fun _ => a) (rf a ha))
      | weak r col' sf inj' rf =>
        refine .weak r (col' ∘ col) (fun i => (congrArg F.parent (sc i)).trans (sf _)) ?_
          (fun t ht => row _ (rf t ht))
        intro i j he
        apply inj; rw [sc i,sc j]
        exact inj' _ _ ((congrArg F.parent (sc i)).symm.trans (he.trans (congrArg F.parent (sc j))))

theorem ExpandedCover.solution {net : J → Table V A} {D : Domains V A}
    {child : K → Table W A} {E : Domains W A} (F : ExpandedCover net D child E)
    {s : V → A} (sol : NetworkSolution net D s) : NetworkSolution child E (s ∘ F.parent) := by
  refine ⟨fun v => (F.domain _ _).mpr (sol.1 _),fun k => ?_⟩
  cases F.row k with
  | weak r cols sc _ rows =>
    have t : (net r).Valid D (s ∘ (net r).scope) :=
      ⟨sol.2 r,fun _ => sol.1 _,fun _ _ h => congrArg s h⟩
    have eqn : (s ∘ F.parent) ∘ (child k).scope = (s ∘ (net r).scope) ∘ cols :=
      funext (fun i => congrArg s (sc i))
    change (s ∘ F.parent) ∘ (child k).scope ∈ (child k).rows
    rw [eqn]; exact (rows _ t).1
  | diagonal v sc rows =>
    have eqn : (s ∘ F.parent) ∘ (child k).scope = fun _ => s v := funext (fun i => congrArg s (sc i))
    change (s ∘ F.parent) ∘ (child k).scope ∈ (child k).rows
    rw [eqn]; exact (rows _ (sol.1 v)).1

theorem ExpandedCover.oneConsistent {net : J → Table V A} {D : Domains V A}
    {child : K → Table W A} {E : Domains W A} (F : ExpandedCover net D child E)
    (one : OneConsistent net D) : OneConsistent child E := by
  rintro ⟨v,a⟩ h k i he
  have ha := (F.domain _ _).mp h
  cases F.row k with
  | weak r cols sc _ rows =>
    obtain ⟨t,ht,eqn⟩ := one _ ha r (cols i) ((sc i).symm.trans (congrArg F.parent he))
    exact ⟨_,rows t ht,eqn⟩
  | diagonal u sc rows =>
    have eu := (congrArg F.parent he).symm.trans (sc i)
    exact ⟨_,rows a (eu ▸ ha),rfl⟩

def Walk.reindex {net : J → Table V A} {u v u' v' : V} (p : Walk net u v)
    (hu : u = u') (hv : v = v') : Walk net u' v' := hu ▸ hv ▸ p

theorem Walk.connects_reindex {net : J → Table V A} {u v u' v' : V} (p : Walk net u v)
    (hu : u = u') (hv : v = v') (D : Domains V A) (a b : A) :
    (p.reindex hu hv).Connects D a b ↔ p.Connects D a b := by subst u'; subst v'; rfl

/-- Every assignment along the parent walk lifts to the chosen child walk.
A step through a reflexive row contracts to a zero-length parent step. -/
theorem ExpandedCover.parent_walk {net : J → Table V A} {D : Domains V A}
    {child : K → Table W A} {E : Domains W A} (F : ExpandedCover net D child E)
    {u v : W} (p : Walk child u v) :
    ∃ q : Walk net (F.parent u) (F.parent v), ∀ a b, q.Connects D a b → p.Connects E a b := by
  induction p with
  | nil => exact ⟨.nil _,fun a b h => ⟨h.1,(F.domain _ _).mpr h.2⟩⟩
  | step r i j p ih =>
    obtain ⟨q,hq⟩ := ih
    cases F.row r with
    | weak s cols sc _ rows =>
      let before := q.reindex rfl (sc i)
      let after := Walk.step s (cols i) (cols j) before
      refine ⟨after.reindex rfl (sc j).symm,fun a b h => ?_⟩
      obtain ⟨t,ht,hc,he⟩ := (Walk.connects_reindex ..).mp h
      exact ⟨_,rows t ht,hq _ _ ((Walk.connects_reindex ..).mp hc),he⟩
    | diagonal v sc rows =>
      refine ⟨q.reindex rfl ((sc i).trans (sc j).symm),fun a b h => ?_⟩
      have hc := (Walk.connects_reindex ..).mp h
      have hd := Walk.end_mem hc
      exact ⟨_,rows b ((sc i) ▸ hd),hq a b hc,rfl⟩

/-- The cycle-consistency conclusion of Zhuk 6.1 for expanded coverings. -/
theorem ExpandedCover.cycleConsistent {net : J → Table V A} {D : Domains V A}
    {child : K → Table W A} {E : Domains W A} (F : ExpandedCover net D child E)
    (cc : CycleConsistent net D) : CycleConsistent child E := by
  refine ⟨F.oneConsistent cc.1,fun v a ha p => ?_⟩
  obtain ⟨q,h⟩ := F.parent_walk p
  exact h a a (cc.2 _ _ ((F.domain _ _).mp ha) q)

end ZhukCSP
