import ZhukCSP.HardnessBounds
import ZhukCSP.HardnessEncoding

namespace ZhukCSP

/-- The idempotent WNU convention of Basic, quantified over every arity. -/
def NoWNU (T : Template S A) := ∀ n (w : Op A n), Poly T w → ¬ IsWNU w

theorem NoWNU.nonempty {T : Template S A} (h : NoWNU T) : Nonempty A := by
  by_contra empty
  let w : Op A 2 := fun x => x 0
  exact h 2 w (poly_proj T 0) ⟨by decide,fun a => (empty ⟨a⟩).elim,
    fun a => (empty ⟨a⟩).elim⟩

/-- Hardness of the finite core, including inputs with equality, repeated
variables, unused variables and no clauses. All tables depend only on T.
For n variables and m rows the compiler writes a vector with the displayed
affine dimensions and the stated bound on tags and variable addresses. -/
theorem finite_core_hardness [Fintype A] (T : Template S A) (core : IsCore T) (none : NoWNU T) :
    ∃ (G : GadgetProgram (pinSig S A) clauseSig) (P : PinTable S A),
      G.dim = Fintype.card A ^ 2 ∧
      G.aux = tableAuxBound (Fintype.card A) (3*G.dim) ∧
      G.width = tableRowBound (pinSig S A) (Fintype.card A) (3*G.dim) ∧
      G.Defines (withPins T) clauseTemplate ∧ P.Exact T ∧ P.facts.size ≤ ∑ s : S.Sym, Fintype.card A ^ S.ar s ∧
      ∀ {n m} (input : Vector (Atom clauseSig (Fin n)) m),
      (Solvable T (indexedInstance (G.compile P input).get) ↔
        Solvable clauseTemplate (indexedInstance input.get)) ∧
      G.variableCount n m = n*G.dim + (n+m)*G.aux + 1 + Fintype.card A ∧
      G.rowCount P n m = (n+m)*G.width + P.facts.size ∧
      GadgetProgram.writeCost (G.compile P input) ≤
        ((n+m)*G.width + P.facts.size) * (3 + Finset.univ.sup S.ar) ∧
      (G.measuredCompile P input).2 ≤
        ((n+m)*G.width + P.facts.size) * (6 + Finset.univ.sup S.ar) := by
  have := none.nonempty
  obtain ⟨F,dim⟩ := boolean_factor_of_no_wnu none
  let K := F.interpretation oneThreeTemplate (fun _ => ⟨![true,false,false],rfl⟩)
  obtain ⟨G,sem,d,ha,hw⟩ := bounded_clause_program K.signedClauses
  obtain ⟨P,hP,hf⟩ := exists_pinTable_bounded T
  exact ⟨G,P,d.trans dim,d ▸ ha,d ▸ hw,sem,hP,hf,fun input => ⟨G.compile_correct P sem hP core input,rfl,rfl,
    G.compile_write_bound P input,(G.measured_compile_spec P input).2⟩⟩

/-- The same compiled rows serve any template retracting onto the hard core. -/
theorem core_retract_hardness [Fintype A] (T : Template S A) {D : Finset A}
    {r : A → D} (hr : Hom T (induced T D) r) (core : IsCore (induced T D))
    (none : NoWNU (induced T D)) :
    ∃ (G : GadgetProgram (pinSig S D) clauseSig) (P : PinTable S D),
      ∀ {n m} (input : Vector (Atom clauseSig (Fin n)) m),
      Solvable T (indexedInstance (G.compile P input).get) ↔
      Solvable clauseTemplate (indexedInstance input.get) := by
  obtain ⟨G,P,_,_,_,_,_,_,h⟩ := finite_core_hardness _ core none
  exact ⟨G,P,fun input => (retract_solvable hr _).trans (h input).1⟩

/-- On an arbitrary finite template, formulate the obstruction using spike
identities on the original template, allowing a nonidentity diagonal. A WNU
on a retract would extend along the retraction and satisfy those identities. -/
theorem finite_template_hardness [Fintype A] (T : Template S A)
    (obstruction : ∀ n (f : Op A n), 2 ≤ n → Poly T f →
      ¬ ∀ a b i j, f (spike i a b) = f (spike j a b)) :
    ∃ (D : Finset A) (G : GadgetProgram (pinSig S D) clauseSig) (P : PinTable S D),
      ∀ {n m} (input : Vector (Atom clauseSig (Fin n)) m),
      Solvable T (indexedInstance (G.compile P input).get) ↔
      Solvable clauseTemplate (indexedInstance input.get) := by
  obtain ⟨D,core,r,hr,_⟩ := exists_core_retract T
  refine ⟨D,core_retract_hardness T hr core ?_⟩
  intro n w hp hw
  let f (x : Tuple A n) := (w (r ∘ x)).val
  have poly : Poly T f := fun s x hx =>
    (induced_inclusion T D) s _ (hp s _ (fun i => hr s _ (hx i)))
  apply obstruction n f hw.1 poly
  intro a b i j
  have idn (l : Fin n) : r ∘ spike l a b = spike l (r a) (r b) := by
    funext k; by_cases h : k = l <;> simp [spike,h]
  exact congrArg Subtype.val ((congrArg w (idn i)).trans
    ((hw.2.2 _ _ i j).trans (congrArg w (idn j)).symm))

/-- NP certificates consist of n carrier symbols, represented here by indices.
The finite numbering and extensional tables are fixed with the template. -/
theorem finite_csp_np_certificate [Fintype A] (T : Template S A) :
    ∃ (L : RelationTables T) (e : Fin (Fintype.card A) ≃ A),
    ∀ {n m} (rows : Vector (Atom S (Fin n)) m),
      (Solvable T (indexedInstance rows.get) ↔ ∃ cert : Vector (Fin (Fintype.card A)) n,
        (@RelationTables.verify _ _ T L _ _ (e.symm.decidableEq) (cert.map e) rows).1 = true) ∧
      ∀ cert : Vector (Fin (Fintype.card A)) n,
        (@RelationTables.verify _ _ T L _ _ (e.symm.decidableEq) (cert.map e) rows).2 ≤
          m * L.comparisonBound := by
  classical
  let L := finiteRelationTables T
  let e := (Fintype.equivFin A).symm
  let _ := e.symm.decidableEq
  refine ⟨L,e,fun rows => ⟨?_,fun c => L.verify_cost (c.map e) rows⟩⟩
  rw [L.certificate_iff]
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨s.map e.symm,by simpa using hs⟩
  · rintro ⟨c,hc⟩; exact ⟨_,hc⟩

theorem oneThree_core : IsCore oneThreeTemplate := by
  intro f hf
  have h := hf () ![false,false,true] rfl
  change (f false).toNat + (f false).toNat + (f true).toNat = 1 at h
  intro a b e
  cases a <;> cases b <;> first | rfl | (cases h0 : f false <;> cases h1 : f true <;> simp_all)

theorem oneThree_noWNU : NoWNU oneThreeTemplate :=
  fun _ f hf hw => oneInThree_no_wnu f ⟨hf (),hw⟩

theorem oneThree_hardness :
    ∃ (G : GadgetProgram (pinSig oneThreeSig Bool) clauseSig) (P : PinTable oneThreeSig Bool),
    ∀ {n m} (input : Vector (Atom clauseSig (Fin n)) m),
      Solvable oneThreeTemplate (indexedInstance (G.compile P input).get) ↔
      Solvable clauseTemplate (indexedInstance input.get) := by
  obtain ⟨G,P,_,_,_,_,_,_,h⟩ := finite_core_hardness oneThreeTemplate oneThree_core oneThree_noWNU
  exact ⟨G,P,fun input => (h input).1⟩

end ZhukCSP
