import ZhukCSP.ComponentReduction
import ZhukCSP.SplitTables
import ZhukCSP.BridgeSupport

namespace ZhukCSP

/-- One walk simultaneously connects all attainable pairs of endpoint values.
Concatenating a path, its reverse, and a second path preserves the pairs of
both paths by cycle consistency. This includes the loop assertion of 6.2. -/
theorem universal_walk [Fintype A] {net : J → Table V A} {D : Domains V A}
    (cc : CycleConsistent net D) {u v} (path : Nonempty (Walk net u v)) :
    ∃ p : Walk net u v, ∀ a b, ConnectedValues net D (u,a) (v,b) → p.Connects D a b := by
  classical
  have aux (U : Finset (A × A)) : ∃ p : Walk net u v,
      ∀ x ∈ U, ConnectedValues net D (u,x.1) (v,x.2) → p.Connects D x.1 x.2 := by
    induction U using Finset.induction_on with
    | empty => exact ⟨path.some,by simp⟩
    | insert x U _ ih =>
      obtain ⟨p,hp⟩ := ih
      by_cases hc : ConnectedValues net D (u,x.1) (v,x.2)
      · obtain ⟨q,hq⟩ := hc
        refine ⟨p.append (p.reverse.append q),fun y hy h => ?_⟩
        apply (Walk.connects_append ..).mpr
        rcases Finset.mem_insert.mp hy with rfl | old
        · obtain ⟨b,hab⟩ := p.supports_forward cc.1 (Walk.end_mem (q.connects_reverse hq))
          exact ⟨b,hab,(Walk.connects_append ..).mpr ⟨y.1,p.connects_reverse hab,hq⟩⟩
        · have prev := hp y old h
          exact ⟨y.2,prev,cc.2 v y.2 (Walk.end_mem prev) (p.reverse.append q)⟩
      · refine ⟨p,fun y hy h => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | old
        · exact (hc h).elim
        · exact hp y old h
  obtain ⟨p,h⟩ := aux Finset.univ
  exact ⟨p,fun a b => h (a,b) (Finset.mem_univ _)⟩

/-- A fixed constraint walk is a compatible binary relation, with the
operations evaluated in the two actual endpoint domains. -/
theorem Walk.closed_on {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (cl : ∀ r, (net r).CompatibleOn D w) {u v} (p : Walk net u v)
    (a : Tuple (DomainAt D u) m) (b : Tuple (DomainAt D v) m)
    (h : ∀ i, p.Connects D (a i).val (b i).val) : p.Connects D (w u a).val (w v b).val := by
  have agree {j k} (eqn : j = k) {x : Tuple (DomainAt D j) m} {y : Tuple (DomainAt D k) m}
      (hx : ∀ i, (x i).val = (y i).val) : (w j x).val = (w k y).val := by
    subst k; exact congrArg (fun t => (w j t).val) (funext (fun i => Subtype.ext (hx i)))
  induction p with
  | nil => exact ⟨agree rfl (fun i => (h i).1),(w _ a).property⟩
  | step r i j p ih =>
    choose t ht hp he using h
    let x (k : Fin m) (l : Fin (net r).arity) : DomainAt D ((net r).scope l) := ⟨t k l,(ht k).2.1 l⟩
    let row (l : Fin (net r).arity) := w _ (fun k => x k l)
    refine ⟨fun l => (row l).val,⟨cl r x (fun k => (ht k).1),fun l => (row l).property,?_⟩,
      ih (fun k => x k i) hp,agree rfl he⟩
    exact fun l g eqn => agree eqn (fun k => (ht k).2.2 l g eqn)

/-- Zhuk 6.2. The relation of being linked by some closed walk is a
congruence on the variable domain. -/
def valueCongruence [Fintype A] {net : J → Table V A} {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} (cl : ∀ r, (net r).CompatibleOn D w)
    (cc : CycleConsistent net D) (v : V) : Congruence (singleAlg (w v)) where
  r a b := ConnectedValues net D (v,a.val) (v,b.val)
  iseqv := {
    refl a := ⟨.nil _,rfl,a.property⟩
    symm := fun ⟨p,h⟩ => ⟨p.reverse,p.connects_reverse h⟩
    trans := connectedValues_trans }
  compat := by
    intro s x y h
    obtain ⟨p,hp⟩ := universal_walk cc (u := v) ⟨.nil v⟩
    exact ⟨p,p.closed_on cl x y (fun i => hp _ _ (h i))⟩

theorem component_subuniverse [Fintype A] {net : J → Table V A} {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} (cl : ∀ r, (net r).CompatibleOn D w)
    (cc : CycleConsistent net D) (idem : ∀ v, Idempotent (w v)) {u v}
    (a : DomainAt D u) (path : Nonempty (Walk net u v)) :
    IsSubuniverse (singleAlg (w v)) {b : DomainAt D v | b.val ∈ componentPart net D (u,a.val) v} := by
  obtain ⟨p,hp⟩ := universal_walk cc path
  intro s x h
  have g := p.closed_on cl (fun _ => a) x (fun i => hp _ _ (h i))
  exact ⟨p,(idem u a) ▸ g⟩

/-- Intersecting a component carrier with the proposed block preserves its
binary-absorbing or central type, provided the intersection is inhabited. -/
theorem component_inherits_reduction [Finite A] {w : Op A m} (hw : SpecialWNU w)
    {D U : Set A} (cl : IsSubuniverse (singleAlg w) D)
    (typeU : BinaryAbsorbs (singleAlg w) U ∨ IsCentral w U) (hit : (Subtype.val ⁻¹' U : Set D).Nonempty) :
    BinaryAbsorbs (singleAlg (subOp cl)) (Subtype.val ⁻¹' U) ∨
      IsCentral (subOp cl) (Subtype.val ⁻¹' U) := by
  have hom : AlgHom (singleAlg (subOp cl)) (singleAlg w) Subtype.val := fun _ _ => rfl
  exact typeU.elim (fun h => Or.inl (preimage_absorbs hom h))
    (fun h => Or.inr (central_preimage_meets (special_wnu_subOp hw cl) hom h hit))

end ZhukCSP
