import ZhukCSP.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

namespace ZhukCSP

/-- Extensional constraint tables, with the variable of each column recorded. -/
structure Table (V A : Type) where
  arity : Nat
  scope : Tuple V arity
  rows : Finset (Tuple A arity)

def atomTable [Fintype A] [DecidableEq A] (T : Template S A)
    (dec : ∀ r, DecidablePred (T.rel r)) : Atom S V → Table V A
  | .eq x y => ⟨2, ![x,y], Finset.univ.filter (fun t => t 0 = t 1)⟩
  | .rel r v => ⟨_, v, @Finset.filter _ (T.rel r) (dec r) Finset.univ⟩

def Table.Satisfied (q : Table V A) (s : V → A) := (s ∘ q.scope) ∈ q.rows

theorem atomTable_correct [Fintype A] [DecidableEq A] (T : Template S A)
    (dec : ∀ r, DecidablePred (T.rel r)) (c : Atom S V) (s : V → A) :
    (atomTable T dec c).Satisfied s ↔ c.eval T s := by
  cases c with
  | rel r v =>
    exact (@Finset.mem_filter _ (T.rel r) (dec r) Finset.univ (s ∘ v)).trans
      ⟨And.right,fun h => ⟨Finset.mem_univ _,h⟩⟩
  | eq x y =>
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

abbrev Domains (V A : Type) := Finset (V × A)

def Table.Valid (q : Table V A) (D : Domains V A) (t : Tuple A q.arity) :=
  t ∈ q.rows ∧ (∀ j, (q.scope j,t j) ∈ D) ∧
    ∀ i j, q.scope i = q.scope j → t i = t j

instance [DecidableEq V] [DecidableEq A] (q : Table V A) (D : Domains V A)
    (t : Tuple A q.arity) : Decidable (q.Valid D t) := by unfold Table.Valid; infer_instance

def Supported (net : J → Table V A) (D : Domains V A) (p : V × A) :=
  ∀ (r : J) (i : Fin (net r).arity), (net r).scope i = p.1 →
    ∃ t, (net r).Valid D t ∧ t i = p.2

instance [Fintype J] [Fintype A] [DecidableEq V] [DecidableEq A]
    (net : J → Table V A) (D : Domains V A) (p : V × A) : Decidable (Supported net D p) := by
  unfold Supported; infer_instance

def OneConsistent (net : J → Table V A) (D : Domains V A) := ∀ p ∈ D, Supported net D p

def InDomain (s : V → A) (D : Domains V A) := ∀ v, (v,s v) ∈ D
def NetworkSolution (net : J → Table V A) (D : Domains V A) (s : V → A) :=
  InDomain s D ∧ ∀ r, (net r).Satisfied s

theorem solution_supported {net : J → Table V A} {D : Domains V A} {s : V → A}
    (h : NetworkSolution net D s) (v : V) : Supported net D (v,s v) := by
  intro r i hi
  exact ⟨s ∘ (net r).scope, ⟨h.2 r, fun j => h.1 _, fun _ _ e => congrArg s e⟩, congrArg s hi⟩

theorem support_mono {net : J → Table V A} {D E : Domains V A} (h : D ⊆ E)
    {p : V × A} (hp : Supported net D p) : Supported net E p := by
  intro r i hi
  obtain ⟨t,⟨ht,hd,he⟩,ha⟩ := hp r i hi
  exact ⟨t,⟨ht,fun j => h (hd j),he⟩,ha⟩

section Pruning
variable [Fintype J] [Fintype A] [DecidableEq V] [DecidableEq A] (net : J → Table V A)

def pruneStep (D : Domains V A) := D.filter (Supported net D)

theorem pruneStep_subset (D : Domains V A) : pruneStep net D ⊆ D := Finset.filter_subset ..

theorem pruneStep_mono {D E : Domains V A} (h : D ⊆ E) : pruneStep net D ⊆ pruneStep net E := by
  intro p hp
  obtain ⟨hd,hs⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨h hd, support_mono h hs⟩

theorem fixed_iff_oneConsistent (D : Domains V A) : pruneStep net D = D ↔ OneConsistent net D := by
  constructor
  · intro h p hp
    have h' : p ∈ pruneStep net D := h.symm ▸ hp
    exact (Finset.mem_filter.mp h').2
  · intro h
    exact Finset.Subset.antisymm (pruneStep_subset ..) (fun p hp => Finset.mem_filter.mpr ⟨hp,h p hp⟩)

/-- Synchronous deletion; stop early at the first fixed point. -/
def enforce (D : Domains V A) : Domains V A :=
  if _h : pruneStep net D = D then D else enforce (pruneStep net D)
termination_by D.card
decreasing_by exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨pruneStep_subset ..,_h⟩)

theorem enforce_spec (D : Domains V A) :
    enforce net D ⊆ D ∧ OneConsistent net (enforce net D) ∧
    ∀ E ⊆ D, OneConsistent net E → E ⊆ enforce net D := by
  induction D using enforce.induct net with
  | case1 D h =>
    rw [enforce, dite_eq_left h]
    exact ⟨Finset.Subset.refl _, (fixed_iff_oneConsistent net D).mp h, fun _ he _ => he⟩
  | case2 D h ih =>
    rw [enforce, dite_eq_right h]
    refine ⟨ih.1.trans (pruneStep_subset ..), ih.2.1, fun E he hc => ih.2.2 E ?_ hc⟩
    simpa only [(fixed_iff_oneConsistent net E).mpr hc] using pruneStep_mono net he

theorem enforce_idempotent (D : Domains V A) : enforce net (enforce net D) = enforce net D := by
  rw [enforce, dite_eq_left ((fixed_iff_oneConsistent ..).mpr (enforce_spec net D).2.1)]

theorem pruneStep_solution_iff (D : Domains V A) (s : V → A) :
    NetworkSolution net (pruneStep net D) s ↔ NetworkSolution net D s :=
  ⟨fun h => ⟨fun v => (pruneStep_subset ..) (h.1 v), h.2⟩,
   fun h => ⟨fun v => Finset.mem_filter.mpr ⟨h.1 v,solution_supported h v⟩,h.2⟩⟩

theorem enforce_solution_iff (D : Domains V A) (s : V → A) :
    NetworkSolution net (enforce net D) s ↔ NetworkSolution net D s := by
  induction D using enforce.induct net with
  | case1 D h => rw [enforce, dite_eq_left h]
  | case2 D h ih => rw [enforce, dite_eq_right h]; exact ih.trans (pruneStep_solution_iff ..)

theorem enforce_csp_iff [Fintype V] {T : Template S A}
    (dec : ∀ r, DecidablePred (T.rel r)) (I : Instance S V) (D : Domains V A) (s : V → A) :
    NetworkSolution (fun r => atomTable T dec (I.atom r))
      (enforce (fun r => atomTable T dec (I.atom r)) D) s ↔ InDomain s D ∧ Solution T I s := by
  rw [enforce_solution_iff]
  exact and_congr_right' (forall_congr' (fun i => atomTable_correct T dec (I.atom i) s))

end Pruning

/-- A walk remembers the constraint and both column choices at each step. -/
inductive Walk (net : J → Table V A) : V → V → Type
  | nil (v) : Walk net v v
  | step {u : V} (r : J) (i j : Fin (net r).arity) (p : Walk net u ((net r).scope i)) :
      Walk net u ((net r).scope j)

def Walk.Connects {net : J → Table V A} {u : V} (D : Domains V A) :
    {v : V} → Walk net u v → A → A → Prop
  | _, .nil _, a, b => a = b ∧ (u,a) ∈ D
  | _, .step r i j p, a, b => ∃ t, (net r).Valid D t ∧ p.Connects D a (t i) ∧ t j = b
termination_by structural _ p _ _ => p

def Walk.append {net : J → Table V A} (p : Walk net u v) : Walk net v w → Walk net u w
  | .nil _ => p
  | .step r i j q => .step r i j (p.append q)
termination_by structural q => q

theorem Walk.end_mem {net : J → Table V A} {D : Domains V A} {p : Walk net u v}
    (h : p.Connects D a b) : (v,b) ∈ D := by
  cases p with
  | nil => exact h.1 ▸ h.2
  | step r i j p => obtain ⟨t, ht, _, rfl⟩ := h; exact ht.2.1 j

theorem Walk.connects_append {net : J → Table V A} (D : Domains V A)
    (p : Walk net u v) (q : Walk net v w) (a b : A) :
    (p.append q).Connects D a b ↔ ∃ c, p.Connects D a c ∧ q.Connects D c b := by
  induction q generalizing b with
  | nil => exact ⟨fun h => ⟨b,h,rfl,Walk.end_mem h⟩,fun ⟨_,h,rfl,_⟩ => h⟩
  | step r i j q ih =>
    constructor
    · rintro ⟨t,ht,h,he⟩
      obtain ⟨c,hp,hq⟩ := (ih _).mp h
      exact ⟨c,hp,t,ht,hq,he⟩
    · rintro ⟨c,hp,t,ht,hq,he⟩
      exact ⟨t,ht,(ih _).mpr ⟨c,hp,hq⟩,he⟩

def CycleConsistent (net : J → Table V A) (D : Domains V A) :=
  OneConsistent net D ∧ ∀ v a, (v,a) ∈ D → ∀ p : Walk net v v, p.Connects D a a

def ConnectedValues (net : J → Table V A) (D : Domains V A) (p q : V × A) :=
  ∃ w : Walk net p.1 q.1, w.Connects D p.2 q.2

def Walk.reverse {net : J → Table V A} {u : V} : {v : V} → Walk net u v → Walk net v u
  | _, .nil _ => .nil _
  | _, .step r i j p => (Walk.step (net := net) r j i (.nil _)).append p.reverse
termination_by structural _ p => p

theorem Walk.connects_reverse {net : J → Table V A} {D : Domains V A} (p : Walk net u v)
    {a b : A} (h : p.Connects D a b) : p.reverse.Connects D b a := by
  induction p generalizing b with
  | nil => exact ⟨h.1.symm,h.1 ▸ h.2⟩
  | step r i j p ih =>
    obtain ⟨t,ht,hp,rfl⟩ := h
    apply (Walk.connects_append ..).mpr
    exact ⟨t i, ⟨t,ht,⟨rfl,ht.2.1 j⟩,rfl⟩,ih hp⟩

theorem connectedValues_trans {net : J → Table V A} {D : Domains V A} {a b c : V × A}
    (h : ConnectedValues net D a b) (g : ConnectedValues net D b c) : ConnectedValues net D a c := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨p.append q,(p.connects_append D q _ _).mpr ⟨_,hp,hq⟩⟩

def linkedComponents (net : J → Table V A) (D : Domains V A) : Setoid {p // p ∈ D} where
  r p q := ConnectedValues net D p.val q.val
  iseqv := {
    refl := fun p => ⟨.nil _,rfl,p.property⟩
    symm := fun ⟨p,hp⟩ => ⟨p.reverse,p.connects_reverse hp⟩
    trans := connectedValues_trans }

theorem Walk.solution_connects {net : J → Table V A} {D : Domains V A} {s : V → A}
    (sol : NetworkSolution net D s) (p : Walk net u v) : p.Connects D (s u) (s v) := by
  induction p with
  | nil => exact ⟨rfl,sol.1 _⟩
  | step r i j p ih =>
    exact ⟨s ∘ (net r).scope, ⟨sol.2 r, fun l => sol.1 _, fun _ _ h => congrArg s h⟩,ih,rfl⟩

end ZhukCSP
