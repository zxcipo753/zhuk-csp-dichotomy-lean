import ZhukCSP.RectangularIncidences
import ZhukCSP.TaggedCoverRows
import ZhukCSP.Crucialization

namespace ZhukCSP

variable {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}

abbrev T2Other (H : RectangularIncidences net D w) (u : V) (θ φ : Congruence (singleAlg (w u))) :=
  {r : J // (net r).mentions u ∧ (H.con r u).r ≠ θ.r ∧ (H.con r u).r ≠ φ.r}

abbrev T2Index (H : RectangularIncidences net D w) (u : V) (θ φ : Congruence (singleAlg (w u))) :=
  (J ⊕ Bool) ⊕ T2Other H u θ φ

/-- T2 sends exactly the second incidence class to the second copy. It adds
both stars and the congruences of every remaining incidence at the split. -/
noncomputable def t2Rows (H : RectangularIncidences net D w) (u : V) (θ φ : Congruence (singleAlg (w u))) :
    T2Index H u θ φ → CopyRow J ({u} : Set V) D := by
  classical
  let x : ({u} : Set V) := ⟨u,rfl⟩
  exact fun k => match k with
    | .inl (.inl r) => .original r (decide ((net r).mentions u ∧ (H.con r u).r = φ.r))
    | .inl (.inr false) => .link x (congruenceStar θ) (fun a _ h => h.contains _ _ (θ.refl a))
    | .inl (.inr true) => .link x (congruenceStar φ) (fun a _ h => h.contains _ _ (φ.refl a))
    | .inr r => .link x (H.con r.val u).r (H.con r.val u).refl

abbrev T3Outside (H : RectangularIncidences net D w) (Ω : Set J) :=
  (x : H.minVars Ω) × {r : J // r ∉ Ω ∧ (net r).mentions x.val}

def T3Crosses (H : RectangularIncidences net D w) (Ω : Set J) (d : T3Outside H Ω) :=
  ∃ a b : DomainAt D d.1.val, ConnectedValues (fun r : Ω => net r.val) D (d.1.val,a.val) (d.1.val,b.val) ∧
    ¬ (H.con d.2.val d.1.val).r a b

abbrev T3Index (H : RectangularIncidences net D w) (Ω : Set J) :=
  (J ⊕ Ω) ⊕ (T3Outside H Ω ⊕ {d : T3Outside H Ω // T3Crosses H Ω d})

noncomputable def t3Delta [Fintype A] [DecidableEq A] [DecidableEq V] (H : RectangularIncidences net D w) (Ω : Set J)
    (irr : ∀ r v, (net r).mentions v → IrreducibleCongruence (H.con r v)) (x : H.minVars Ω) :=
  optimalCongruence (irr x.property.choose x.val x.property.choose_spec.2.1)

/-- The delta chosen at a minimal variable is independent of the witnessing
component incidence whenever the incidences there are pairwise adjacent. -/
theorem t3Delta_agrees [Fintype A] [DecidableEq A] [DecidableEq V] (H : RectangularIncidences net D w) (Ω : Set J)
    (irr : ∀ r v, (net r).mentions v → IrreducibleCongruence (H.con r v)) (x : H.minVars Ω)
    (adj : ∀ r ∈ Ω, ∀ k ∈ Ω, (net r).mentions x.val → (net k).mentions x.val →
      AdjacentCongruences (H.con r x.val) (H.con k x.val))
    {r} (hr : r ∈ Ω) (occ : (net r).mentions x.val) :
    (t3Delta H Ω irr x).r = (optimalCongruence (irr r x.val occ)).r :=
  optimal_eq_of_adjacent _ _ (adj _ x.property.choose_spec.1 _ hr x.property.choose_spec.2.1 occ)

/-- T3 keeps the component, moves outside constraints, adds the compatible
cover of every component table on the other copies, and adds precisely the
outside stars and crossed optimal-congruence tests. -/
noncomputable def t3Rows [Fintype A] [DecidableEq A] [DecidableEq V] (H : RectangularIncidences net D w) (Ω : Set J)
    (irr : ∀ r v, (net r).mentions v → IrreducibleCongruence (H.con r v)) :
    T3Index H Ω → CopyRow J (H.minVars Ω) D := by
  classical
  exact fun k => match k with
    | .inl (.inl r) => .original r (decide (r ∉ Ω))
    | .inl (.inr r) => .shadow r.val true
    | .inr (.inl d) => .link d.1 (congruenceStar (H.con d.2.val d.1.val))
        (fun a _ h => h.contains _ _ ((H.con d.2.val d.1.val).refl a))
    | .inr (.inr ⟨d,_⟩) => .link d.1 (t3Delta H Ω irr d.1).r (t3Delta H Ω irr d.1).refl

theorem t2_expanded [Finite V] [Fintype A] (H : RectangularIncidences net D w) (u : V)
    (θ φ : Congruence (singleAlg (w u))) :
    ∃ F : ExpandedCover net D (fun k => (t2Rows H u θ φ k).table net w) (copyDomains {u} D),
      F.parent = copyParent {u} := ⟨CopyRow.expanded w _,rfl⟩

theorem t3_expanded [Finite V] [Fintype A] [DecidableEq A] [DecidableEq V] (H : RectangularIncidences net D w) (Ω : Set J)
    (irr : ∀ r v, (net r).mentions v → IrreducibleCongruence (H.con r v)) :
    ∃ F : ExpandedCover net D (fun k => (t3Rows H Ω irr k).table net w) (copyDomains (H.minVars Ω) D),
      F.parent = copyParent (H.minVars Ω) := ⟨CopyRow.expanded w _,rfl⟩

end ZhukCSP
