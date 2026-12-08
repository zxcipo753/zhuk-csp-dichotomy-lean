import ZhukCSP.ComponentReduction
import Mathlib.Data.Fintype.Sigma

namespace ZhukCSP

/-- A rooted tree formula. A row node has fresh copies of its child formulas,
glued only at their respective root columns. A meet identifies two roots.
Repeated variable names in a single table retain their equality constraint. -/
inductive SupportTree (net : J → Table V A) : V → Type
  | leaf (v : V) : SupportTree net v
  | meet {v} (left right : SupportTree net v) : SupportTree net v
  | row (r : J) (i : Fin (net r).arity)
      (kids : (j : Fin (net r).arity) → SupportTree net ((net r).scope j)) :
      SupportTree net ((net r).scope i)

def SupportTree.Holds {net : J → Table V A} (D : Domains V A) {v} : SupportTree net v → A → Prop
  | .leaf u, a => (u,a) ∈ D
  | .meet l r, a => l.Holds D a ∧ r.Holds D a
  | .row r i children, a => ∃ t, (net r).Valid D t ∧ t i = a ∧ ∀ j, (children j).Holds D (t j)

theorem SupportTree.root_mem {net : J → Table V A} {D : Domains V A} {v a}
    (t : SupportTree net v) (h : t.Holds D a) : (v,a) ∈ D := by
  induction t with
  | leaf => exact h
  | meet _ _ ih _ => exact ih h.1
  | row r i kids _ => obtain ⟨z,hz,rfl,_⟩ := h; exact hz.2.1 i

theorem SupportTree.supported {net : J → Table V A} {D E : Domains V A} (sub : E ⊆ D)
    (one : OneConsistent net E) {v} (t : SupportTree net v) {a} (h : (v,a) ∈ E) : t.Holds D a := by
  induction t generalizing a with
  | leaf => exact sub h
  | meet _ _ l r => exact ⟨l h,r h⟩
  | row r i kids ih =>
    obtain ⟨z,hz,e⟩ := one _ h r i rfl
    exact ⟨z,⟨hz.1,fun j => sub (hz.2.1 j),hz.2.2⟩,e,fun j => ih j (hz.2.1 j)⟩

def TreeDomains (net : J → Table V A) (base D : Domains V A) :=
  ∀ v, ∃ t : SupportTree net v, ∀ a, (v,a) ∈ D ↔ t.Holds base a

theorem SupportTree.conjoin {net : J → Table V A} {D : Domains V A} (v : V) (t : SupportTree net v)
    {I : Type} (more : I → SupportTree net v) (L : Finset I) :
    ∃ z : SupportTree net v, ∀ a, z.Holds D a ↔ t.Holds D a ∧ ∀ i ∈ L, (more i).Holds D a := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨t,by simp⟩
  | insert i L _ ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨.meet z (more i),fun a => ?_⟩
    change z.Holds D a ∧ (more i).Holds D a ↔ _
    rw [hz,Finset.forall_mem_insert]; tauto

variable {J : Type} [Fintype J] [Fintype A] [DecidableEq A] [DecidableEq V] {net : J → Table V A}

theorem treeDomains_prune {D E : Domains V A} (rep : TreeDomains net D E) :
    TreeDomains net D (pruneStep net E) := by
  classical
  choose tree eval using rep
  have sub : E ⊆ D := by
    rintro ⟨v,a⟩ h
    exact (tree v).root_mem ((eval v a).mp h)
  intro v
  let Inc := {ri : (r : J) × Fin (net r).arity // (net ri.1).scope ri.2 = v}
  let : Fintype Inc := Fintype.ofFinite _
  let atInc (k : Inc) : SupportTree net v := k.property ▸ SupportTree.row k.val.1 k.val.2 (fun j => tree _)
  have test (k : Inc) (a : A) : (atInc k).Holds D a ↔ ∃ t, (net k.val.1).Valid E t ∧ t k.val.2 = a := by
    obtain ⟨⟨r,i⟩,e⟩ := k
    change (e ▸ SupportTree.row r i (fun j => tree _ ) : SupportTree net v).Holds D a ↔ _
    subst v
    constructor
    · rintro ⟨t,h,h0,g⟩
      exact ⟨t,⟨h.1,fun j => (eval _ _).mpr (g j),h.2.2⟩,h0⟩
    · rintro ⟨t,h,h0⟩
      exact ⟨t,⟨h.1,fun j => sub (h.2.1 j),h.2.2⟩,h0,fun j => (eval _ _).mp (h.2.1 j)⟩
  obtain ⟨t,ht⟩ := SupportTree.conjoin (D := D) v (tree v) atInc Finset.univ
  refine ⟨t,fun a => ?_⟩
  rw [ht,← eval]
  constructor
  · intro h; obtain ⟨h,s⟩ := Finset.mem_filter.mp h
    exact ⟨h,fun k _ => (test k a).mpr (s _ _ k.property)⟩
  · rintro ⟨h,s⟩
    exact Finset.mem_filter.mpr ⟨h,fun r i e => (test ⟨⟨r,i⟩,e⟩ a).mp (s _ (Finset.mem_univ _))⟩

/-- The greatest one-consistent restriction is defined at each variable by a
single finite rooted tree formula in the initial domains (9.1, first part). -/
theorem enforce_tree_domains (net : J → Table V A) (D : Domains V A) : TreeDomains net D (enforce net D) := by
  have keep (E) (h : TreeDomains net D E) : TreeDomains net D (enforce net E) := by
    induction E using enforce.induct net with
    | case1 E eqn => rw [enforce,dite_eq_left eqn]; exact h
    | case2 E ne ih => rw [enforce,dite_eq_right ne]; exact ih (treeDomains_prune h)
  exact keep D (fun v => ⟨.leaf v,fun _ => Iff.rfl⟩)

/-- Obstruction alternative of 9.1. An empty surviving domain is witnessed
by a concrete rooted tree with no admissible root value. -/
theorem tree_obstruction_iff (net : J → Table V A) (D : Domains V A) :
    (¬ ∃ E ⊆ D, OneConsistent net E ∧ ∀ v, ∃ a, (v,a) ∈ E) ↔
      ∃ (v : V) (t : SupportTree net v), ∀ a, ¬ t.Holds D a := by
  classical
  constructor
  · intro no
    have spec := enforce_spec net D
    have noall : ¬ ∀ v, ∃ a, (v,a) ∈ enforce net D := fun h => no ⟨_,spec.1,spec.2.1,h⟩
    push Not at noall; obtain ⟨v,h⟩ := noall
    obtain ⟨t,ht⟩ := enforce_tree_domains net D v
    exact ⟨v,t,fun a has => h a ((ht a).mpr has)⟩
  · rintro ⟨v,t,h⟩ ⟨E,sub,one,inh⟩
    obtain ⟨a,ha⟩ := inh v; exact h a (t.supported sub one ha)

end ZhukCSP
