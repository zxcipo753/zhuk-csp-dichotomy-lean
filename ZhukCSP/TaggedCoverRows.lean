import ZhukCSP.ConstraintCovers

namespace ZhukCSP

/-- An unmarked variable retains one copy. A marked variable has two
distinguishable occurrences, both carrying the parent domain. -/
abbrev CopyVar (S : Set V) := {v : V // v ∉ S} ⊕ (S × Bool)

def copyParent (S : Set V) : CopyVar S → V := Sum.elim Subtype.val (fun z => z.1.val)

noncomputable def copySide (S : Set V) (side : Bool) (v : V) : CopyVar S := by
  classical exact if h : v ∈ S then .inr (⟨v,h⟩,side) else .inl ⟨v,h⟩

@[simp] theorem copyParent_side (S : Set V) (side : Bool) (v : V) :
    copyParent S (copySide S side v) = v := by classical by_cases h : v ∈ S <;> simp [copySide,copyParent,h]

theorem copySide_of_parent {S : Set V} {b : Bool} {x y : V}
    (h : copyParent S (copySide S b x) = copyParent S (copySide S b y)) : copySide S b x = copySide S b y :=
  congrArg (copySide S b) ((copyParent_side S b x).symm.trans (h.trans (copyParent_side S b y)))

theorem copySide_agree {S : Set V} {v} (h : v ∉ S) (b c : Bool) : copySide S b v = copySide S c v := by
  classical simp [copySide,h]

noncomputable def copyDomains [Finite V] [Finite A] (S : Set V) (D : Domains V A) : Domains (CopyVar S) A := by
  classical
  let := Fintype.ofFinite (CopyVar S)
  let := Fintype.ofFinite A
  exact Finset.univ.filter fun p => (copyParent S p.1,p.2) ∈ D

@[simp] theorem mem_copyDomains [Finite V] [Finite A] {S : Set V} {D : Domains V A} {x a} :
    (x,a) ∈ copyDomains S D ↔ (copyParent S x,a) ∈ D := by classical simp [copyDomains]

def Table.renameOn (q : Table V A) (f : V → W) : Table W A := ⟨q.arity,f ∘ q.scope,q.rows⟩

theorem Table.valid_renameSide [Finite V] [Finite A] (q : Table V A) (S : Set V) (b : Bool)
    {D : Domains V A} {z} (h : q.Valid D z) : (q.renameOn (copySide S b)).Valid (copyDomains S D) z := by
  refine ⟨h.1,fun i => mem_copyDomains.mpr ?_,fun i j e => h.2.2 i j ?_⟩
  · simpa [Table.renameOn,Function.comp_def] using h.2.1 i
  · simpa [Table.renameOn,Function.comp_def] using congrArg (copyParent S) e

/-- The only constraint shapes introduced in T2 and T3. Link relations
are evaluated in the actual common parent domain. -/
inductive CopyRow (J : Type) (S : Set V) (D : Domains V A) : Type
  | original (r : J) (side : Bool)
  | shadow (r : J) (side : Bool)
  | link (x : S) (R : DomainAt D x → DomainAt D x → Prop) (refl : ∀ a, R a a)

namespace CopyRow

variable [Finite V] [Fintype A] {S : Set V} {net : J → Table V A} {D : Domains V A}

noncomputable def table (net : J → Table V A) (w : ∀ v, Op (DomainAt D v) m) :
    CopyRow J S D → Table (CopyVar S) A
  | .original r b => (net r).renameOn (copySide S b)
  | .shadow r b => ((net r).cover w).renameOn (copySide S b)
  | .link x R _ => by
    classical exact ⟨2,![Sum.inr (x,false),Sum.inr (x,true)],Finset.univ.filter
      (fun z => ∃ a b : DomainAt D x, a.val = z 0 ∧ b.val = z 1 ∧ R a b)⟩

omit [Finite V] in
theorem link_iff (w : ∀ v, Op (DomainAt D v) m) (x : S) (R : DomainAt D x → DomainAt D x → Prop)
    (refl : ∀ a, R a a) (s : CopyVar S → A) :
    ((link x R refl).table net w).Satisfied s ↔ ∃ a b : DomainAt D x,
      a.val = s (.inr (x,false)) ∧ b.val = s (.inr (x,true)) ∧ R a b := by
  classical
  change _ ∈ Finset.filter _ Finset.univ ↔ _
  exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

noncomputable def evidence (w : ∀ v, Op (DomainAt D v) m) (row : CopyRow J S D) :
    CoverRow (copyParent S) net D (row.table net w) (copyDomains S D) := by
  cases row with
  | original r b =>
    exact .weak r id (fun i => copyParent_side ..)
      (fun _ _ h => copySide_of_parent h)
      (fun _ h => (net r).valid_renameSide S b h)
  | shadow r b =>
    exact .weak r id (fun i => copyParent_side ..)
      (fun _ _ h => copySide_of_parent h)
      (fun _ h => ((net r).cover w).valid_renameSide S b ((net r).valid_cover w h))
  | link x R refl =>
    refine .diagonal x.val (fun i => by fin_cases i <;> rfl) (fun a ha => ?_)
    classical
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨a,ha⟩,⟨a,ha⟩,rfl,rfl,refl _⟩,
      fun i => mem_copyDomains.mpr ?_,fun _ _ _ => rfl⟩
    fin_cases i <;> exact ha

noncomputable def expanded (w : ∀ v, Op (DomainAt D v) m) (rows : K → CopyRow J S D) :
    ExpandedCover net D (fun k => (rows k).table net w) (copyDomains S D) :=
  ⟨copyParent S,fun _ _ => mem_copyDomains,fun k => (rows k).evidence w⟩

theorem expanded_parent (w : ∀ v, Op (DomainAt D v) m) (rows : K → CopyRow J S D) :
    (expanded (net := net) w rows).parent = copyParent S := rfl

end CopyRow
end ZhukCSP
