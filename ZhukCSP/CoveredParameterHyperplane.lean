import ZhukCSP.RetainedPrimeIncidence
import ZhukCSP.CoverPrimeRestriction

namespace ZhukCSP.Simplified

variable {V W J K A G Q : Type} [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}
    {child : K → Table W A} {E : Domains W A} (F : ExpandedCover net S.domains child E)

/-- The expanded-cover branch of Theorem 44. Subdirectness after all
original rows are weakened forces a retained row. Its transported prime
label tests the solutions of the original network at every parameter. -/
theorem covered_parameter_hyperplane [AddCommGroup G] {qop : Op Q (m+2)}
    (read : DomainAssignment S.domains → Q) (φ : G → Q) (hg : Idempotent (sumOp (K := G) (m+2)))
    (hr : AlgHom (singleAlg (piOp S.op)) (singleAlg qop) read)
    (hφ : AlgHom (singleAlg (sumOp (m+2))) (singleAlg qop) φ)
    (distinct : ∀ r, Function.Injective (net r).scope) (normalized : ∀ k, Function.Injective (child k).scope)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (old : CycleConsistent net S.domains)
    (all : SolutionsSubdirect (fun r => (net r).cover S.op) S.domains)
    (tables : ∀ k, (child k).CompatibleOn E F.stage.op) (H : RectangularIncidences child E F.stage.op)
    (linked : InstanceLinked child E) (conn : ConnectedIncidences H) (missing : ¬ SolutionsSubdirect child E)
    (critical : ∀ k, ∃ z ∈ relationCover (singleAlg (piOp fun i => F.stage.op ((child k).scope i)))
      ((child k).typedRows E), z ∉ (child k).typedRows E)
    (weak : ∀ g r, ∃ x : DomainAssignment S.domains, read x = φ g ∧
      (∀ j, j ≠ r → (net j).Satisfied x.values) ∧ ((net r).cover S.op).Satisfied x.values) :
    let U := {g | ∃ x ∈ tableSolutions net S.domains, read x = φ g}
    U = ∅ ∨ U = Set.univ ∨ ∃ p, p.Prime ∧ ∃ (l : G →+ ZMod p) (c : ZMod p),
      Function.Surjective l ∧ U = {g | l g = c} := by
  classical
  intro U
  by_cases empty : U = ∅
  · exact Or.inl empty
  obtain ⟨g,x,sx,_⟩ := Set.nonempty_iff_ne_empty.mpr empty
  let _ (v : V) : Nonempty (DomainAt S.domains v) := ⟨x v⟩
  have sc := F.solution (s := x.values) ⟨fun v => (x v).property,sx⟩
  obtain ⟨k,o,inj,same⟩ := F.retained_of_weakened_subdirect distinct normalized tables all missing
  have cols : Nonempty (Fin (child k).arity) := by
    by_contra no
    obtain ⟨z,_,bad⟩ := critical k
    have e : (fun i => (z i).val) = (x.values ∘ F.parent) ∘ (child k).scope :=
      funext fun i => (no ⟨i⟩).elim
    exact bad ((congrArg (· ∈ (child k).rows) e).mpr (sc.2 k))
  obtain ⟨i⟩ := cols
  have cc := F.cycleConsistent old
  obtain ⟨irr,p,hp,hi,⟨label⟩⟩ := critical_prime_incidence H cc linked conn tables F.stage.special critical k i
  obtain ⟨irr',⟨label'⟩⟩ := o.retained_prime inj same i old.1 (cl _) cc.1 (tables k) (H.rect k i) irr label
  let _ : Fact p.Prime := ⟨hp⟩
  have cert := parameter_set_at_prime read φ hg hr hφ cl old.1 o.index (o.columns i)
    (o.retained_rectangle inj same i (H.rect k i)) irr' label' hi (fun g => weak g o.index)
  exact cert.imp_right fun alt => alt.imp_right fun cert' => ⟨p,hp,cert'⟩

end ZhukCSP.Simplified
