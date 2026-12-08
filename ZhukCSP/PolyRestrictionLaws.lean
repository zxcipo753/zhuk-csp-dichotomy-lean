import ZhukCSP.RestrictionPolicy
import ZhukCSP.PolyQuotientKernels
import ZhukCSP.PolyMixedEquations
import ZhukCSP.PolyWeakening
import ZhukCSP.SplitTables

namespace ZhukCSP

open Search

/-- The single-variable, priority-sensitive restrictions of 5.5 and 5.6
on every finite input over the fixed carrier and operation. -/
structure NonlinearSafeRestriction (w : Op (Fin d) m) : Prop where
  restrict : ∀ {n} (qs : Input n d), Algorithm.RestrictionLaws qs (fun _ => w)

namespace PolyLaws

def domainOp {w : Op (Fin d) m} {D : State n d} (cl : DomainsClosed (fun _ => w) D)
    (v : Fin n) : Op (DomainAt D v) m := fun x =>
  ⟨w (fun j => (x j).val),cl v _ (fun j => (x j).property)⟩

/-- The data in hypotheses 4 and 5 of Theorem 5.7, with one block per
distinct characteristic in the parameter product. -/
structure Parameters (w : Op (Fin d) m) (D : State n d) where
  closed : DomainsClosed (fun _ => w) D
  chart : ∀ v, PolyLinear.Chart (domainOp closed v)
  minimal : ∀ v a b, ((chart v).kernel.r a b) ↔ (PolyLinear.intersection (domainOp closed v)).r a b
  blocks : Nat
  p : Fin blocks → Nat
  prime : ∀ i, (p i).Prime
  distinct : Function.Injective p
  dim : Fin blocks → Nat
  eval : PolyMixed.Space p dim → (v : Fin n) → (i : (chart v).I) → ZMod ((chart v).p i)
  hom : ∀ (x : Fin m → PolyMixed.Space p dim) v i, eval (fun j k => ∑ r : Fin m, x r j k) v i = ∑ r, eval (x r) v i

def Parameters.Lifts {w : Op (Fin d) m} {D : State n d} (P : Parameters w D) (qs : Input n d) (x : PolyMixed.Space P.p P.dim) :=
  ∃ y : DomainAssignment D, (∀ r, (listNetwork qs r).Satisfied y.values) ∧
    ∀ v, (P.chart v).read (y v) = P.eval x v

/-- Mathematical hypotheses on the linked weakened instance; each
single-row weakening must cover the entire parameter space. -/
structure Regular {w : Op (Fin d) m} {D : State n d} (P : Parameters w D) (qs : Input n d) : Prop where
  special : SpecialWNU w
  live : ∀ v, ∃ a, (v,a) ∈ D
  tables : ∀ q ∈ qs, q.ClosedRows (fun _ => w)
  cycle : CycleConsistent (listNetwork qs) D
  irreducible : Irreducible (listNetwork qs) D
  linked : InstanceLinked (listNetwork qs) D
  free : ∀ v, BinaryFree (singleAlg (domainOp P.closed v)) ∧ CenterFree (domainOp P.closed v)
  simultaneous : SolutionsSubdirect (listNetwork (PolyWeakening.every w D qs)) D

structure Premises {w : Op (Fin d) m} {D : State n d} (P : Parameters w D) (qs : Input n d) : Prop
    extends Regular P qs where
  individual : ∀ r x, P.Lifts (PolyWeakening.single w D qs r) x

end PolyLaws

/-- The empty, full, or prime hyperplane conclusion of 5.7. All quantifiers
range over concrete tables, quotient maps, and their actual solution fibres. -/
structure LinearWeakeningLaw (w : Op (Fin d) m) : Prop where
  fibres : ∀ {n} {D : State n d} (P : PolyLaws.Parameters w D) (qs : Input n d),
    PolyLaws.Premises P qs →
    (∀ x, ¬ P.Lifts qs x) ∨ (∀ x, P.Lifts qs x) ∨
    ∃ (q : Nat) (_ : q.Prime) (f : PolyMixed.Space P.p P.dim →+ ZMod q) (c : ZMod q),
      Function.Surjective f ∧ ∀ x, P.Lifts qs x ↔ f x = c

theorem LinearWeakeningLaw.recover {w : Op (Fin d) m} (law : LinearWeakeningLaw w)
    {D : State n d} (P : PolyLaws.Parameters w D) (qs : Input n d) (pre : PolyLaws.Premises P qs)
    (test : PolyMixed.Space P.p P.dim → Bool) (spec : ∀ x, test x = true ↔ P.Lifts qs x)
    {u t} (hit : P.Lifts qs u) (miss : test t = false) :
    ∃ i, ∃ h : Fact (P.p i).Prime, ∀ x,
      (@PolyMixed.learn _ _ _ _ i h test t).dot (x i) =
      (@PolyMixed.learn _ _ _ _ i h test t).rhs ↔ P.Lifts qs x := by
  rcases law.fibres P qs pre with none | all | ⟨q,prime,f,c,onto,eqn⟩
  · exact (none u hit).elim
  · have h := (spec t).mpr (all t); simp [miss] at h
  · let _ : Fact q.Prime := ⟨prime⟩
    obtain ⟨i,rfl⟩ := PolyMixed.characteristic_occurs P.prime f onto
    exact ⟨i,inferInstance,fun x => (PolyMixed.learn_correct P.prime P.distinct i test t f c
      (fun y => (spec y).trans (eqn y)) miss x).trans (spec x)⟩

end ZhukCSP
