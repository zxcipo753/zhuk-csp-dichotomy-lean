import ZhukCSP.ListParameterReduction

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} {I : Type} [Fintype I] {p : I → Nat}

/-- Turn a jointly onto coordinate presentation of the least linear
quotient into the chart in Theorem 44. Joint surjectivity chooses the
origin with all coordinates zero. -/
noncomputable def chartOfReads (prime : ∀ i, (p i).Prime)
    (read : X → (i : I) → ZMod (p i)) (onto : Function.Surjective read)
    (law : ∀ x i, read (X.op x) i = ∑ j, read (x j) i)
    (minimal : ∀ a b, read a = read b ↔ (primeKernel X.op).r a b) : LinearQuotientChart X := by
  classical
  let c (i : I) : PrimeSumCoordinate X.op :=
    ⟨p i,prime i,fun a => read a i,fun z => by
      obtain ⟨a,h⟩ := onto (Function.update 0 i z)
      exact ⟨a,by simpa using congrFun h i⟩,fun _ x => law x i⟩
  let o := (onto 0).choose
  exact ⟨I,inferInstance,c,o,fun i => congrFun (onto 0).choose_spec i,fun a b =>
    (full_linear_intersection a b).trans ((minimal a b).symm.trans ⟨congrFun,funext⟩)⟩

variable {V J A G : Type} [Fintype V] [Fintype J] [Fintype A] [AddCommGroup G]
    {S : StrategyStage V A m} {N : J → Table V A} {I' : V → Type} [∀ v, Fintype (I' v)]
    {p' : (v : V) → I' v → Nat}

/-- The raw parameter law in surjective scalar coordinates, with
occurrence-indexed single-row weakening and simultaneous weakening. -/
theorem raw_scalar_fibres (prime : ∀ v i, (p' v i).Prime)
    (read : (v : V) → DomainAt S.domains v → (i : I' v) → ZMod (p' v i))
    (onto : ∀ v, Function.Surjective (read v)) (law : ∀ v x i, read v (S.op v x) i = ∑ j, read v (x j) i)
    (minimal : ∀ v a b, read v a = read v b ↔ (primeKernel (S.op v)).r a b)
    (eval : G → (v : V) → (i : I' v) → ZMod (p' v i))
    (maps : ∀ x : Fin (m+2) → G, ∀ v i, eval (∑ j, x j) v i = ∑ j, eval (x j) v i)
    {w : V → Op A (m+2)} (ambient : ∀ v x, (S.op v x).val = w v (fun j => (x j).val))
    (cl : ∀ r, (N r).CompatibleOn S.domains S.op) (cc : CycleConsistent N S.domains) (irr : Irreducible N S.domains)
    (free : ∀ v, BinaryFree (singleAlg (S.op v)))
    (all : ∀ v a, (v,a) ∈ S.domains → ∃ x : DomainAssignment S.domains, (x v).val=a ∧ ∀ r, (N r).hitsRaw S.domains w x)
    (weak : ∀ g r, ∃ x : DomainAssignment S.domains, (∀ v, read v (x v) = eval g v) ∧
      (∀ s, s ≠ r → (N s).Satisfied x.values) ∧ (N r).hitsRaw S.domains w x) :
    let lifts (g : G) := ∃ x ∈ tableSolutions N S.domains, ∀ v, read v (x v)=eval g v
    (∀ g, ¬ lifts g) ∨ (∀ g, lifts g) ∨ ∃ q, q.Prime ∧ ∃ (f : G →+ ZMod q) (b : ZMod q),
      Function.Surjective f ∧ ∀ g, lifts g ↔ f g=b := by
  classical
  let P (v) := chartOfReads (X := domainAlg S.special v) (prime v) (read v) (onto v) (law v) (minimal v)
  let φ (g : G) (v : V) : (P v).group := ⟨eval g v,onto v _⟩
  have hom : AlgHom (singleAlg (sumOp (K := G) (m+2))) (singleAlg (sumOp (m+2))) φ := by
    intro _ x; funext v; apply Subtype.ext; funext i
    let ev : ((v : V) → (P v).group) →+ ZMod (p' v i) :=
      { toFun := fun t => (t v).val i, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact (maps x v i).trans (map_sum ev (φ ∘ x) Finset.univ).symm
  have eqn (x : DomainAssignment S.domains) (g : G) : readClasses P x=φ g ↔ ∀ v, read v (x v)=eval g v :=
    ⟨fun e v => congrArg Subtype.val (congrFun e v),fun e => funext (fun v => Subtype.ext (e v))⟩
  let L := {g | ∃ x ∈ tableSolutions N S.domains, ∀ v, read v (x v)=eval g v}
  have sets : {g | ∃ x ∈ tableSolutions N S.domains, readClasses P x=φ g}=L := Set.ext (fun _ =>
    exists_congr fun _ => and_congr_right' (eqn ..))
  have res := raw_parameter_fibres (net := N) P hom ambient cl cc irr (fun v C ne ba _ => free v C ba ne) all
    (fun g r => by obtain ⟨x,e,rest⟩ := weak g r; exact ⟨x,(eqn x g).mpr e,rest⟩)
  dsimp only at res ⊢
  rw [sets] at res
  rcases res with no | yes | ⟨p,hp,f,b,sur,cut⟩
  · exact Or.inl (fun x hx => (Set.eq_empty_iff_forall_notMem.mp no x) hx)
  · exact Or.inr (Or.inl (Set.eq_univ_iff_forall.mp yes))
  · exact Or.inr (Or.inr ⟨p,hp,f,b,sur,Set.ext_iff.mp cut⟩)

end ZhukCSP.Simplified
