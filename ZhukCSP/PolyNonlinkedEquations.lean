import ZhukCSP.PolyCoordinateSweep
import ZhukCSP.PolyNonlinked
import ZhukCSP.PolyPinProgress

namespace ZhukCSP.PolyCoordinate

open Search PolyCheckTuple PolyIrreducibility

structure Scalar (n d p : Nat) where
  variableIndex : Fin n
  read : Fin d → ZMod p

def value (coord : Fin N → Scalar n d p) (s : Fin n → Fin d) : Points p N :=
  fun i => (coord i).read (s (coord i).variableIndex)

def image (coord : Fin N → Scalar n d p) (qs : Input n d) (D : State n d) : Set (Points p N) :=
  {x | ∃ s, NetworkSolution (listNetwork qs) D s ∧ value coord s = x}

def selectMask (coord : Fin N → Scalar n d p) (I : Finset (Fin N)) (y : Points p N) : Mask n d :=
  fun v a => decide (∀ i ∈ I, (coord i).variableIndex = v → (coord i).read a = y i)

theorem selectMask_spec (coord : Fin N → Scalar n d p) (qs : Input n d) (D : State n d) (I y) :
    Sat qs (pinned D (selectMask coord I y)) ↔ Projects (image coord qs D) I y := by
  constructor
  · rintro ⟨s,hs,rows⟩
    exact ⟨value coord s,⟨s,⟨fun v => (Finset.mem_filter.mp (hs v)).1,rows⟩,rfl⟩,fun i hi =>
      (of_decide_eq_true (Finset.mem_filter.mp (hs (coord i).variableIndex)).2) i hi rfl⟩
  · rintro ⟨_,⟨s,hs,rfl⟩,same⟩
    exact ⟨s,⟨fun v => Finset.mem_filter.mpr ⟨hs.1 v,decide_eq_true (by
      intro i hi eqn; change (coord i).variableIndex = v at eqn; subst v; exact same i hi)⟩,hs.2⟩⟩

/-- Partial labels pin colours on their original variables before the value
component split. Only proper component instances are passed to the worker. -/
def findEquations [Fact p.Prime] (coord : Fin N → Scalar n d p) (sub : Subsolver n d)
    (qs : Input n d) (D : State n d) (root : Fin n) :=
  learnAll (fun I y => check sub qs D (selectMask coord I y) root)

theorem image_heap {w : Op (Fin d) (m+2)} (coord : Fin N → Scalar n d p) (qs : Input n d) (D : State n d)
    (cl : PolySolve.ClosedInput w qs) (dom : DomainsClosed (fun _ => w) D)
    (term : ∀ i a b c, ((coord i).variableIndex,a) ∈ D → ((coord i).variableIndex,b) ∈ D →
      ((coord i).variableIndex,c) ∈ D →
      (coord i).read (w (Fin.cons a (Fin.cons c (fun _ : Fin m => b)))) =
        (coord i).read a - (coord i).read b + (coord i).read c) : HeapClosed (image coord qs D) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  let a : Fin (m+2) → Fin n → Fin d := Fin.cons x (Fin.cons z (fun _ => y))
  have sat : ∀ j, NetworkSolution (listNetwork qs) D (a j) :=
    Fin.forall_fin_succ.mpr ⟨hx,Fin.forall_fin_succ.mpr ⟨hz,fun _ => hy⟩⟩
  let s v := w (fun j => a j v)
  refine ⟨s,⟨fun v => dom v _ (fun j => (sat j).1 v),fun r => cl _ (qs.get_mem r) _ (fun j => (sat j).2 r)⟩,?_⟩
  funext i; let v := (coord i).variableIndex
  have eqn : (fun j => a j v) = Fin.cons (x v) (Fin.cons (z v) (fun _ : Fin m => y v)) := by
    funext j; exact Fin.cases rfl (fun l => Fin.cases rfl (fun _ => rfl) l) j
  change (coord i).read (w (fun j => a j v)) = _
  rw [eqn]; exact term i _ _ _ (hx.1 _) (hy.1 _) (hz.1 _)

theorem findEquations_spec [Fact p.Prime] (coord : Fin N → Scalar n d p) (sub : Subsolver n d)
    (qs : Input n d) (D : State n d) (root : Fin n) (split : PolyNonlinked.canSplit qs D root = true)
    (heap : HeapClosed (image coord qs D))
    (child : ∀ I y a, (root,a) ∈ D → let E := part qs D (selectMask coord I y) (root,a)
      sub qs E = true ↔ Sat qs E) (x) :
    (∃ rs ∈ findEquations coord sub qs D root, Gaussian.Satisfies rs x) ↔ x ∈ image coord qs D := by
  obtain ⟨occ,nf,_⟩ := PolyNonlinked.split_spec split
  exact learnAll_spec _ heap _ (fun I y => (check_iff _ _ nf occ (child I y)).trans (selectMask_spec ..)) x

end ZhukCSP.PolyCoordinate
