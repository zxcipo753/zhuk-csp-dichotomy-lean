import ZhukCSP.Consistency
import ZhukCSP.FiniteDescent

namespace ZhukCSP

abbrev PairState (V A : Type) := Finset ((V × A) × (V × A))

/-- Intersection of all applicable two-column projections. In particular, two
occurrences of the same variable must receive the same value. -/
def PairAllowed (net : J → Table V A) (D : Domains V A) (p q : V × A) :=
  (p.1 = q.1 → p.2 = q.2) ∧ ∀ r (i j : Fin (net r).arity),
    (net r).scope i = p.1 → (net r).scope j = q.1 →
    ∃ t, (net r).Valid D t ∧ t i = p.2 ∧ t j = q.2

instance [Fintype J] [Fintype A] [DecidableEq V] [DecidableEq A]
    (net : J → Table V A) (D : Domains V A) (p q : V × A) : Decidable (PairAllowed net D p q) := by
  unfold PairAllowed; infer_instance

def pairSeed [Fintype J] [Fintype A] [DecidableEq V] [DecidableEq A]
    (net : J → Table V A) (D : Domains V A) : PairState V A :=
  (D ×ˢ D).filter (fun t => PairAllowed net D t.1 t.2)

variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

def pairStep (R : PairState V A) : PairState V A :=
  R.filter (fun t => ∀ v : V, ∃ b : A, (t.1,(v,b)) ∈ R ∧ ((v,b),t.2) ∈ R)

def pairClose (R : PairState V A) : PairState V A × Nat :=
  FiniteDescent.run (fun T => (pairStep T,1)) (fun _ => Finset.filter_subset ..) R

theorem pairClose_spec (R : PairState V A) :
    pairStep (pairClose R).1 = (pairClose R).1 ∧ (pairClose R).1 ⊆ R ∧
      (pairClose R).2 ≤ R.card+1 := by
  let pass := fun T : PairState V A => (pairStep T,1)
  have sub (T) : (pass T).1 ⊆ T := Finset.filter_subset ..
  refine ⟨FiniteDescent.fixed pass sub R,FiniteDescent.subset pass sub R,?_⟩
  exact (FiniteDescent.cost_le (fun T : PairState V A => (pairStep T,1))
    (fun _ => Finset.filter_subset ..) R 1 (fun _ _ => le_refl _)).trans (by simp)

def ContainsAssignment (R : PairState V A) (s : V → A) :=
  ∀ u v, ((u,s u),(v,s v)) ∈ R

theorem pairClose_keeps (R : PairState V A) (s : V → A) (h : ContainsAssignment R s) :
    ContainsAssignment (pairClose R).1 s := by
  apply FiniteDescent.invariant (fun T => (pairStep T,1)) (fun _ => Finset.filter_subset ..)
    (fun T => ContainsAssignment T s) _ R h
  intro T ht u v
  exact Finset.mem_filter.mpr ⟨ht _ _,fun k => ⟨s k,ht u k,ht k v⟩⟩

variable [Fintype J] (net : J → Table V A)

omit [Fintype V] in
theorem pairSeed_solution {D : Domains V A} {s : V → A} (h : NetworkSolution net D s) :
    ContainsAssignment (pairSeed net D) s := by
  intro u v
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1 u,h.1 v⟩,congrArg s,?_⟩
  intro r i j ei ej
  exact ⟨s ∘ (net r).scope,⟨h.2 r,fun _ => h.1 _,fun _ _ e => congrArg s e⟩,congrArg s ei,congrArg s ej⟩

omit [Fintype V] in
theorem pairSeed_card (D : Domains V A) : (pairSeed net D).card ≤ D.card^2 := by
  simpa [pairSeed,pow_two] using (Finset.card_le_card (Finset.filter_subset (fun t : (V × A) × (V × A) =>
    PairAllowed net D t.1 t.2) (D ×ˢ D)))

/-- Any surviving pair can be followed along *every specified walk*. The
intermediate value is selected from the fixed-point test for that walk's
penultimate variable. The witnesses for individual edges are actual rows. -/
theorem pair_fixed_connects {R : PairState V A} {D : Domains V A}
    (fixed : pairStep R = R) (seed : R ⊆ pairSeed net D) {u v a b}
    (p : Walk net u v) (mem : ((u,a),(v,b)) ∈ R) : p.Connects D a b := by
  induction p generalizing b with
  | nil =>
    have h := Finset.mem_filter.mp (seed mem)
    exact ⟨h.2.1 rfl,(Finset.mem_product.mp h.1).1⟩
  | step r i j path ih =>
    have h := Finset.mem_filter.mp (show _ ∈ pairStep R from fixed.symm ▸ mem)
    obtain ⟨c,hc,hd⟩ := h.2 ((net r).scope i)
    obtain ⟨t,ht,hi,hj⟩ := (Finset.mem_filter.mp (seed hd)).2.2 r i j rfl rfl
    exact ⟨t,ht,hi.symm ▸ ih hc,hj⟩

end ZhukCSP
