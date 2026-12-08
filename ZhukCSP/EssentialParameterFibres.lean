import ZhukCSP.MissingScalarIncidence
import ZhukCSP.Theorem41
import ZhukCSP.Theorem44

namespace ZhukCSP.Simplified

variable {V J A G : Type} [Fintype V] [Finite J] [Fintype A] [AddCommGroup G]
    {S : StrategyStage V A m} {N : J → Table V A}

/-- The parameter conclusion on essential scopes does not require
linkedness of the original instance. In the connected branch the last
scalar pin supplies the prime label. The covering branch uses the linked
subinstance selected by Theorem 41 itself. -/
theorem essential_parameter_fibres (P : ∀ v, LinearQuotientChart (domainAlg S.special v))
    {φ : G → ((v : V) → (P v).group)}
    (hom : AlgHom (singleAlg (sumOp (K := G) (m+2))) (singleAlg (sumOp (m+2))) φ)
    (distinct : ∀ r, Function.Injective (N r).scope) (ess : ∀ r i, (N r).essentialColumn S.domains i)
    (cl : ∀ r, (N r).CompatibleOn S.domains S.op) (cc : CycleConsistent N S.domains)
    (irr : Irreducible N S.domains) (free : ∀ v, SFree (domainAlg S.special v))
    (all : SolutionsSubdirect (fun r => (N r).cover S.op) S.domains)
    (weak : ∀ g r, ∃ x : DomainAssignment S.domains, readClasses P x = φ g ∧
      (∀ s, s ≠ r → (N s).Satisfied x.values) ∧ ((N r).cover S.op).Satisfied x.values) :
    let U := {g | ∃ x ∈ tableSolutions N S.domains, readClasses P x = φ g}
    U = ∅ ∨ U = Set.univ ∨ ∃ p, p.Prime ∧ ∃ (f : G →+ ZMod p) (c : ZMod p),
      Function.Surjective f ∧ U = {g | f g=c} := by
  classical
  let _ (v) : Nonempty (DomainAt S.domains v) := ⟨(P v).origin⟩
  let B := readClasses P '' tableSolutions N S.domains
  change φ ⁻¹' B = ∅ ∨ φ ⁻¹' B = Set.univ ∨ _
  apply classify_on_parameter_image B (class_sum_idem P) hom
  intro K ψ idem hψ lift
  have weaken (k : K) (r : J) : ∃ x : DomainAssignment S.domains, readClasses P x = ψ k ∧
      (∀ s, s ≠ r → (N s).Satisfied x.values) ∧ ((N r).cover S.op).Satisfied x.values := by
    obtain ⟨g,e⟩ := lift k
    rw [e]
    exact weak g r
  by_cases empty : ψ ⁻¹' B = ∅
  · exact Or.inl empty
  by_cases full : ψ ⁻¹' B = Set.univ
  · exact Or.inr (Or.inl full)
  obtain ⟨b,absent⟩ := Classical.not_forall.mp (fun all => full (Set.eq_univ_iff_forall.mpr all))
  obtain ⟨g,x,sx,ex⟩ := Set.nonempty_iff_ne_empty.mpr empty
  rcases parameter_class_consistency P cl cc.1 distinct free (ψ b) with ⟨r,out⟩ | ⟨C,root,cls,one⟩
  · exact (sum_hom_quotient_empty_row P idem hψ r (cl r) b out (fun k => weaken k r)).imp_right Or.inr
  have typed (y : DomainAssignment S.domains) :
      (∀ v, y v ∈ (C v).elts) ↔ readClasses P y = ψ b :=
    ⟨fun h => funext (fun v => (cls v _).mp (h v)),fun e v => (cls v _).mpr (congrFun e v)⟩
  have crucial : CrucialRows N S.domains S.op {y | ∀ v, y v ∈ (C v).elts} := by
    refine ⟨fun ⟨y,by',sy⟩ => absent ⟨y,sy,(typed y).mp by'⟩,?_⟩
    intro r; obtain ⟨y,e,rest,w⟩ := weaken b r
    exact ⟨y,(typed y).mpr e,rest,w⟩
  cases ((zhuk_41 distinct ess cl cc irr C root one).1 crucial).2 with
  | connected H conn sd _ =>
    choose a ha using fun v => (C v).live
    obtain ⟨r,⟨i⟩⟩ := exists_crucial_incidence (S := S) crucial ⟨a,ha⟩ ⟨x,sx⟩
    have ir := conn.1 r _ ((show (N r).mentions ((N r).scope i) from ⟨i,rfl⟩))
    rw [incidence_canonical H (one_of_solution_subdirect sd) cl r i] at ir
    obtain ⟨p,hp,hi,⟨label⟩⟩ := missing_scalar_incidence P cl sd ⟨x,sx⟩ (ψ b) absent r i (H.rect r i) ir (weaken b r)
    let _ : Fact p.Prime := ⟨hp⟩
    exact (parameter_set_at_prime (readClasses P) ψ idem (classes_hom P) hψ cl cc.1 r i (H.rect r i) ir
      label hi (fun k => weaken k r)).imp_right (fun h => h.imp_right (fun a => ⟨p,hp,a⟩))
  | covered F Ω normal H conn lk miss bad =>
    exact covered_parameter_hyperplane (F.onRows Ω) (readClasses P) ψ idem (classes_hom P) hψ distinct
      (fun r => normal r.val r.property) cl cc all (fun r => F.closed r.val) H lk conn miss
      (fun r => row_witness_of_crucial bad r.val) weaken

end ZhukCSP.Simplified
