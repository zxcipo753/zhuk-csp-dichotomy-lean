import ZhukCSP.CycleClosure

namespace ZhukCSP

def DomainsClosed (w : V → Op A k) (D : Domains V A) :=
  ∀ v x, (∀ j, (v,x j) ∈ D) → (v,w v x) ∈ D

def Table.ClosedRows (q : Table V A) (w : V → Op A k) :=
  ∀ x : Fin k → Tuple A q.arity, (∀ j, x j ∈ q.rows) →
    (fun i => w (q.scope i) (fun j => x j i)) ∈ q.rows

def PairsClosed (w : V → Op A k) (R : PairState V A) :=
  ∀ u v x y, (∀ j, ((u,x j),(v,y j)) ∈ R) → ((u,w u x),(v,w v y)) ∈ R

theorem Table.valid_closed {q : Table V A} {w : V → Op A k} {D : Domains V A}
    (cl : q.ClosedRows w) (dom : DomainsClosed w D) {x : Fin k → Tuple A q.arity}
    (hx : ∀ j, q.Valid D (x j)) : q.Valid D (fun i => w (q.scope i) (fun j => x j i)) := by
  refine ⟨cl _ (fun j => (hx j).1),fun i => dom _ _ (fun j => (hx j).2.1 i),?_⟩
  intro i l e; dsimp only; rw [e]; exact congrArg _ (funext (fun j => (hx j).2.2 i l e))

variable [Fintype V] [Fintype A] [Fintype J] [DecidableEq V] [DecidableEq A]
    {net : J → Table V A} {w : V → Op A k}

omit [Fintype V] in
theorem pairSeed_closed (cl : ∀ r, (net r).ClosedRows w) {D} (dom : DomainsClosed w D) :
    PairsClosed w (pairSeed net D) := by
  intro u v x y hall
  have h (j) := Finset.mem_filter.mp (hall j)
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨dom _ _ (fun j => (Finset.mem_product.mp (h j).1).1),
    dom _ _ (fun j => (Finset.mem_product.mp (h j).1).2)⟩,?_,?_⟩
  · intro e; change u = v at e; subst v; exact congrArg (w u) (funext (fun j => (h j).2.1 rfl))
  · intro r i l ei el
    choose t ht h1 h2 using fun j => (h j).2.2 r i l ei el
    exact ⟨_,(net r).valid_closed (cl r) dom ht,ei ▸ congrArg _ (funext h1),el ▸ congrArg _ (funext h2)⟩

theorem pairStep_closed {R : PairState V A} (h : PairsClosed w R) : PairsClosed w (pairStep R) := by
  intro u v x y hs
  refine Finset.mem_filter.mpr ⟨h _ _ _ _ (fun j => (Finset.mem_filter.mp (hs j)).1),fun t => ?_⟩
  choose b h1 h2 using fun j => (Finset.mem_filter.mp (hs j)).2 t
  exact ⟨w t b,h _ _ _ _ h1,h _ _ _ _ h2⟩

theorem pairClose_closed {R : PairState V A} (h : PairsClosed w R) : PairsClosed w (pairClose R).1 :=
  FiniteDescent.invariant (fun T => (pairStep T,1)) (fun _ => Finset.filter_subset ..) (PairsClosed w)
    (fun _ => pairStep_closed) R h

theorem cyclePass_closed (cl : ∀ r, (net r).ClosedRows w) {D} (h : DomainsClosed w D) :
    DomainsClosed w (cyclePass net D).1 := by
  intro v x hx
  exact Finset.mem_filter.mpr ⟨h _ _ (fun j => (Finset.mem_filter.mp (hx j)).1),
    pairClose_closed (pairSeed_closed cl h) v v x x (fun j => (Finset.mem_filter.mp (hx j)).2)⟩

theorem cyclePrune_closed (cl : ∀ r, (net r).ClosedRows w) {D} (h : DomainsClosed w D) :
    DomainsClosed w (cyclePrune net D).1 :=
  FiniteDescent.invariant (cyclePass net) (cyclePass_subset net) (DomainsClosed w) (fun _ => cyclePass_closed cl) D h

end ZhukCSP
