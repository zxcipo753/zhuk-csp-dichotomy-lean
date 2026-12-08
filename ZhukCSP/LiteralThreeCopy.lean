import ZhukCSP.RenamedStrategyNetworks

namespace ZhukCSP.CornerNetwork

/-- Original private names use the extra option tag. The three other tags
give each copy its own private variables; the two boundary names are shared. -/
abbrev Var (X H : Type) := (Bool × X) ⊕ (Option (Fin 3) × H)

def parent : Var X H → X ⊕ H := Sum.elim (fun p => .inl p.2) (fun p => .inr p.2)
def original : X ⊕ H → Var X H := Sum.elim (fun x => .inl (false,x)) (fun h => .inr (none,h))

noncomputable def side (cut : Set X) (r : Fin 3) (x : X) : Bool := by
  classical exact if (r = 0 ∧ x ∈ cut) ∨ (r = 2 ∧ x ∉ cut) then false else true

noncomputable def copySite (cut : Set X) (r : Fin 3) : X ⊕ H → Var X H :=
  Sum.elim (fun x => .inl (side cut r x,x)) (fun h => .inr (some r,h))

theorem parent_original (v : X ⊕ H) : parent (original v) = v := by cases v <;> rfl
theorem parent_copy (cut : Set X) (r : Fin 3) (v : X ⊕ H) : parent (copySite cut r v) = v := by cases v <;> rfl

def exterior (X H : Type) : Set (Var X H) := Sum.elim (fun _ => True) (fun p => p.1 ≠ none)
def interior (X H : Type) : Set (Var X H) := Sum.elim (fun p => p.1 = false) (fun p => p.1 = none)

variable {J L X H A : Type} (N : J → Table X A) (U : L → Table (X ⊕ H) A)

def base : J ⊕ L → Table (X ⊕ H) A := Sum.elim (fun j => (N j).renameOn Sum.inl) U
def old (r : L) : Table (Var X H) A := (U r).renameOn original

noncomputable def replaced (cut : Set X) : J ⊕ (Fin 3 × L) → Table (Var X H) A :=
  Sum.elim (fun j => (N j).renameOn (fun x => original (Sum.inl x)))
    (fun k => (U k.2).renameOn (copySite cut k.1))

def oldRows : RenamedRows U (old U) parent :=
  ⟨id,fun _ => original,fun _ => parent_original,fun _ => rfl⟩

noncomputable def replacedRows (cut : Set X) : RenamedRows (base N U) (replaced N U cut) parent where
  origin := Sum.elim Sum.inl (fun k => .inr k.2)
  site := Sum.elim (fun _ => original) (fun k => copySite cut k.1)
  sectionAt := Sum.rec (fun _ => parent_original) (fun k => parent_copy cut k.1)
  table := Sum.rec (fun _ => rfl) (fun _ => rfl)

noncomputable def jointRows (cut : Set X) :
    RenamedRows (base N U) (Sum.elim (replaced N U cut) (old U)) parent where
  origin := Sum.elim (replacedRows N U cut).origin Sum.inr
  site := Sum.elim (replacedRows N U cut).site (fun _ => original)
  sectionAt := Sum.rec (replacedRows N U cut).sectionAt (fun _ => parent_original)
  table := Sum.rec (replacedRows N U cut).table (fun _ => rfl)

theorem exterior_columns (cut : Set X) (r) (i : Fin (replaced N U cut r).arity) :
    (replaced N U cut r).scope i ∈ exterior X H := by
  cases r with
  | inl => trivial
  | inr k =>
    change copySite cut k.1 ((U k.2).scope i) ∈ _
    cases (U k.2).scope i with
    | inl => trivial
    | inr => exact Option.some_ne_none _

theorem interior_columns (r) (i : Fin (old U r).arity) : (old U r).scope i ∈ interior X H := by
  change original ((U r).scope i) ∈ _
  cases (U r).scope i <;> rfl

theorem restore [Fintype (Var X H)] [Fintype A] {D : Domains (X ⊕ H) A} {cut}
    {s} (h : NetworkSolution (Sum.elim (replaced N U cut) (old U)) (variableDomains parent D) s) :
    NetworkSolution (base N U) D (s ∘ original) := by
  refine ⟨fun v => ?_,fun j => ?_⟩
  · have hv := mem_variableDomains.mp (h.1 (original v))
    rwa [parent_original] at hv
  · cases j with
    | inl j => exact h.2 (.inl (.inl j))
    | inr r => exact h.2 (.inr r)

end ZhukCSP.CornerNetwork
