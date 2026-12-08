import ZhukCSP.CrossingDividingPins
import ZhukCSP.RectangularStrongParents

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {B P C U D : Subalg X}

/-- Find the first proper step which loses a prescribed inhabited set.
Its parent has strictly shorter history than the terminal algebra. -/
theorem TaggedHistory.first_disjoint (p : TaggedHistory (Subalg.full X) B) (D : Subalg X)
    (miss : ¬ (B.elts ∩ D.elts).Nonempty) :
    ∃ (P U : Subalg X) (K : StrongType) (σ : Congruence (algebra X)) (q : TaggedHistory (Subalg.full X) P), q.length < p.length ∧
      StepAt K σ U P ∧ B.elts ⊆ U.elts ∧ (P.elts ∩ D.elts).Nonempty ∧ ¬ (U.elts ∩ D.elts).Nonempty := by
  classical
  induction p with
  | root => exact (miss (D.live.mono (fun _ h => ⟨trivial,h⟩))).elim
  | @next Q B T τ q s ih =>
    by_cases h : (Q.elts ∩ D.elts).Nonempty
    · exact ⟨Q,B,T,τ,q,Nat.lt_succ_self _,s,Set.Subset.rfl,h,miss⟩
    · obtain ⟨P,U,K,σ,r,short,st,le,hit,fail⟩ := ih h
      exact ⟨P,U,K,σ,r,Nat.lt_succ_of_lt short,st,s.1.subset.trans le,hit,fail⟩

/-- First loss along a homogeneous dividing path, with the global tag
retained and its child still containing the terminal algebra. -/
theorem FactorPath.first_disjoint {t} (root : Strong B (Subalg.full X)) (p : FactorPath t C B) (U : Subalg X)
    (hit : (U.elts ∩ B.elts).Nonempty) (miss : ¬ (U.elts ∩ C.elts).Nonempty) :
    ∃ P D σ, Strong P (Subalg.full X) ∧ StepAt (.factor t) σ D P ∧ C.elts ⊆ D.elts ∧
      (U.elts ∩ P.elts).Nonempty ∧ ¬ (U.elts ∩ D.elts).Nonempty := by
  classical
  induction p with
  | refl => exact (miss hit).elim
  | @cons C Q B e prev ih =>
    obtain ⟨τ,s⟩ := e
    by_cases h : (U.elts ∩ Q.elts).Nonempty
    · exact ⟨Q,C,τ,prev.strong.trans root,s,Set.Subset.rfl,h,miss⟩
    · obtain ⟨P,D,σ,pr,st,le,old,fail⟩ := ih root hit h
      exact ⟨P,D,σ,pr,st,s.1.subset.trans le,old,fail⟩

/-- The type of a lost step is read from an independent MT path crossing
it. All intersection witnesses are actual elements of the ambient algebra. -/
theorem crossing_multi_type (pr : Strong P (Subalg.full X)) (br : Strong B (Subalg.full X))
    {K σ t} (step : StepAt K σ U P) (multi : MultiStep t C B)
    (inB : (U.elts ∩ B.elts).Nonempty) (inP : (P.elts ∩ C.elts).Nonempty)
    (out : ¬ (U.elts ∩ C.elts).Nonempty) : StepAt (.factor t) σ U P := by
  obtain ⟨E,V,τ,er,st,le,old,fail⟩ := (multi_factor_path br multi).first_disjoint br U inB out
  exact crossing_dividing_type pr er step st old (inP.mono (Set.inter_subset_inter_right _ le)) fail

end ZhukCSP.Simplified

