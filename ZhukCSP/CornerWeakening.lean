import ZhukCSP.AffineStrategyDomains
import ZhukCSP.CoverIrreducibility

namespace ZhukCSP

variable {J V A : Type} [Fintype A] {S : StrategyStage V A m}

def Table.cornerRowsAt (q : Table V A) (D : Domains V A) (cut : Set (Fin q.arity)) :=
  cornerExtension cut (q.typedRows D)

noncomputable def Table.cornerTable (q : Table V A) (D : Domains V A) (cut : Set (Fin q.arity)) :=
  q.onScope (q.cornerRowsAt D cut)

omit [Fintype A] in
theorem Table.corner_closed (q : Table V A) (cut : Set (Fin q.arity)) (cl : q.CompatibleOn S.domains S.op) :
    IsSubuniverse (singleAlg (piOp (fun i => S.op (q.scope i)))) (q.cornerRowsAt S.domains cut) := by
  unfold Table.cornerRowsAt
  rw [← cornerFormula_defines]
  exact CopyFormula.defines_closed _ (fun _ => cl)

theorem Table.corner_valid (q : Table V A) (cut : Set (Fin q.arity)) {D E : Domains V A} (le : E ⊆ D)
    {t} (h : q.Valid E t) : (q.cornerTable D cut).Valid E t :=
  ⟨(q.valid_onScope (cornerExtension_contains cut _) (show q.Valid D t from
    ⟨h.1,fun i => le (h.2.1 i),h.2.2⟩)).1,h.2⟩

def cornerTableCover (q : Table V A) (net : J → Table V A) (cut : Set (Fin q.arity))
    {D E : Domains V A} (le : E ⊆ D) :
    ExpandedCover (Option.elim' q net) E (Option.elim' (q.cornerTable D cut) net) E where
  parent := id
  domain := fun _ _ => Iff.rfl
  row r := by cases r with
    | none => exact .weak none id (fun _ => rfl) (fun _ _ e => e) (fun _ h => q.corner_valid cut le h)
    | some k => exact .weak (some k) id (fun _ => rfl) (fun _ _ e => e) (fun _ h => h)

/-- A satisfying assignment of the weakened table gives the three old
rows at the indicated cut, with old domain witnesses for their middle row. -/
theorem Table.corner_witness (q : Table V A) {D E : Domains V A} (cut : Set (Fin q.arity)) (le : E ⊆ D)
    {s : V → A} (fit : InDomain s E) (h : (q.cornerTable D cut).Satisfied s) :
    ∃ b : Fin q.arity → A, (∀ i, (q.scope i,b i) ∈ D) ∧
      spliceTuple cut (s ∘ q.scope) b ∈ q.rows ∧ b ∈ q.rows ∧ spliceTuple cut b (s ∘ q.scope) ∈ q.rows := by
  classical
  let a : q.Local D := fun i => ⟨s _,le (fit _)⟩
  obtain ⟨b,fst,mid,last⟩ := (q.mem_onScope (q.cornerRowsAt D cut) a).mp h
  refine ⟨fun i => (b i).val,fun i => (b i).property,?_,mid,?_⟩
  · have e : (fun i => (spliceTuple cut a b i).val) = spliceTuple cut (s ∘ q.scope) (fun i => (b i).val) := by
      funext i; by_cases hi : i ∈ cut <;> simp [spliceTuple,hi,a]
    exact (congrArg (· ∈ q.rows) e).mp fst
  · have e : (fun i => (spliceTuple cut b a i).val) = spliceTuple cut (fun i => (b i).val) (s ∘ q.scope) := by
      funext i; by_cases hi : i ∈ cut <;> simp [spliceTuple,hi,a]
    exact (congrArg (· ∈ q.rows) e).mp last

end ZhukCSP
