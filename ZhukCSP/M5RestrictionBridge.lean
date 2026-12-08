import ZhukCSP.ListScalarCharts
import ZhukCSP.RawListScopes
import ZhukCSP.PolynomialCutFactors
import ZhukCSP.PolyRestrictionLaws

namespace ZhukCSP.Phase12Assembly

open Search Simplified

theorem enumerates (w : Op (Fin d) m) (D : State n d) (q : Table (Fin n) (Fin d)) (U)
    (h : q.RawStrict D (fun _ => w) U) :
    Table.mk q.arity q.scope U ∈ PolyWeakening.alternatives w D q := by
  apply List.mem_map.mpr
  refine ⟨U,?_,rfl⟩
  simpa [PolyWeakening.ordered] using (PolyWeakening.all_supersets w D q U).mpr h

theorem linearWeakeningLaw (w : Op (Fin d) m) : LinearWeakeningLaw w := by
  constructor
  intro n D P qs pre
  cases m with
  | zero => have := pre.special.1.1; omega
  | succ k =>
    cases k with
    | zero => have := pre.special.1.1; omega
    | succ k =>
      let S : StrategyStage (Fin n) (Fin d) k :=
        ⟨D,PolyLaws.domainOp P.closed,fun v => special_wnu_subOp pre.special
          (show IsSubuniverse (singleAlg w) {a | (v,a) ∈ D} from fun _ x h => P.closed v x h)⟩
      have kernel v (a b : DomainAt D v) :
          (P.chart v).read a = (P.chart v).read b ↔ (primeKernel (S.op v)).r a b := by
        apply (P.minimal v a b).trans
        constructor
        · intro h p hp f onto hom; exact h ⟨p,hp.out,f,onto,fun x => hom () x⟩
        · intro h f; let _ : Fact f.p.Prime := ⟨f.prime⟩
          exact h f.p f.read f.onto (fun _ x => f.law x)
      suffices result : (∀ g, ¬ P.Lifts qs g) ∨ (∀ g, P.Lifts qs g) ∨
          ∃ q, q.Prime ∧ ∃ (f : PolyMixed.Space P.p P.dim →+ ZMod q) (c : ZMod q),
            Function.Surjective f ∧ ∀ g, P.Lifts qs g ↔ f g=c by
        exact result.imp_right (fun a => a.imp_right (fun ⟨q,hp,h⟩ => ⟨q,hp,h⟩))
      apply raw_scalar_fibres (S := S) (N := listNetwork qs) (w := fun _ => w) (fun v => (P.chart v).prime)
        (fun v => (P.chart v).read) (fun v => (P.chart v).onto) (fun v => (P.chart v).law)
        kernel P.eval
      · intro x v i
        rw [show (∑ j, x j) = (fun a b => ∑ j, x j a b) from by
          funext a b; simp only [Finset.sum_apply]]
        exact P.hom x v i
      · exact fun _ _ => rfl
      · exact fun r x h => pre.tables _ (qs.get_mem r) (fun j i => (x j i).val) h
      · exact pre.cycle
      · exact pre.irreducible
      · exact fun v => (pre.free v).1
      · exact raw_all_of_flatMap (fun q _ => enumerates w D q) pre.simultaneous
      · intro g r
        obtain ⟨x,rows,read⟩ := pre.individual r g
        exact ⟨x,read,raw_single_of_splice r x (enumerates w D _) rows⟩

theorem nonlinearTwoValues (w : Op (Fin d) m) (small : d≤2) : NonlinearSafeRestriction w :=
  ⟨fun qs => Algorithm.restriction_laws_two_values small qs⟩

/-- Applies to every arity and every finite carrier size, including the empty carrier. -/
theorem nonlinearSafeRestriction (w : Op (Fin d) m) : NonlinearSafeRestriction w :=
  ⟨fun qs => Algorithm.geometric_restriction_laws qs⟩

end ZhukCSP.Phase12Assembly

