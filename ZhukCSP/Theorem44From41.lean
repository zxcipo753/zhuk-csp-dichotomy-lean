import ZhukCSP.ParameterClassConsistency
import ZhukCSP.CoveredParameterHyperplane
import ZhukCSP.CrucialCoverAlternative
import ZhukCSP.TranslatedParameterFibres

namespace ZhukCSP.Simplified

variable {V J A G : Type} [Fintype A] [AddCommGroup G] {S : StrategyStage V A m} {net : J → Table V A}

/-- The complete deduction of Theorem 44 from the structural alternative
of 41 for the given instance. The call uses a one-consistent strong box at a
missing parameter. All three cases classify the original parameter set. -/
theorem theorem44_from_crucial_alternative (P : ∀ v, LinearQuotientChart (domainAlg S.special v))
    {φ : G → ((v : V) → (P v).group)} (hg : Idempotent (sumOp (K := G) (m+2)))
    (hom : AlgHom (singleAlg (sumOp (K := G) (m+2))) (singleAlg (sumOp (m+2))) φ)
    (distinct : ∀ r, Function.Injective (net r).scope) (cl : ∀ r, (net r).CompatibleOn S.domains S.op)
    (cc : CycleConsistent net S.domains) (linked : InstanceLinked net S.domains)
    (free : ∀ v, SFree (domainAlg S.special v))
    (all : SolutionsSubdirect (fun r => (net r).cover S.op) S.domains)
    (weak : ∀ g r, ∃ x : DomainAssignment S.domains, readClasses P x = φ g ∧
      (∀ s, s ≠ r → (net s).Satisfied x.values) ∧ ((net r).cover S.op).Satisfied x.values)
    (structural : ∀ C : ∀ v, Subalg (domainAlg S.special v),
      (∀ v, Strong (C v) (@Subalg.full _ (domainAlg S.special v) ⟨(P v).origin⟩)) →
      OneConsistent net (boxDomains S.domains (fun v => (C v).elts)) →
      CrucialRows net S.domains S.op {x | ∀ v, x v ∈ (C v).elts} →
      CrucialCoverAlternative net S (fun v => (C v).elts)) :
    let U := {g | ∃ x ∈ tableSolutions net S.domains, readClasses P x = φ g}
    U = ∅ ∨ U = Set.univ ∨ ∃ p, p.Prime ∧ ∃ (f : G →+ ZMod p) (c : ZMod p),
      Function.Surjective f ∧ U = {g | f g = c} := by
  classical
  intro U
  by_cases empty : U = ∅
  · exact Or.inl empty
  by_cases full : U = Set.univ
  · exact Or.inr (Or.inl full)
  obtain ⟨b,absent⟩ := Classical.not_forall.mp (fun all => full (Set.eq_univ_iff_forall.mpr all))
  let _ (v : V) : Nonempty (DomainAt S.domains v) := ⟨(P v).origin⟩
  rcases parameter_class_consistency P cl cc.1 distinct free (φ b) with ⟨r,out⟩ | ⟨C,root,cls,one⟩
  · exact (sum_hom_quotient_empty_row P hg hom r (cl r) b out (fun g => weak g r)).imp_right Or.inr
  have typed (x : DomainAssignment S.domains) :
      (∀ v, x v ∈ (C v).elts) ↔ readClasses P x = φ b :=
    ⟨fun h => funext (fun v => (cls v _).mp (h v)),fun e v => (cls v _).mpr (congrFun e v)⟩
  have crucial : CrucialRows net S.domains S.op {x | ∀ v, x v ∈ (C v).elts} := by
    refine ⟨fun ⟨x,bx,sx⟩ => absent ⟨x,sx,(typed _).mp bx⟩,fun r => ?_⟩
    obtain ⟨x,e,other,hw⟩ := weak b r
    exact ⟨x,(typed _).mpr e,other,hw⟩
  cases structural C root one crucial with
  | connected H conn sd lin =>
    obtain ⟨_,x,sx,_⟩ := Set.nonempty_iff_ne_empty.mpr empty
    choose a ha using fun v => (C v).live
    obtain ⟨r,⟨i⟩⟩ := exists_crucial_incidence (S := S) crucial ⟨a,ha⟩ ⟨x,sx⟩
    exact sum_hom_quotient_connected P hg hom H cc linked conn cl r i weak
  | covered F Ω normal H conn lk miss bad =>
    exact covered_parameter_hyperplane (F.onRows Ω) (readClasses P) φ hg (classes_hom P) hom distinct
      (fun r => normal r.val r.property) cl cc all (fun r => F.closed r.val) H lk conn miss
      (fun r => row_witness_of_crucial bad r.val) weak

end ZhukCSP.Simplified
