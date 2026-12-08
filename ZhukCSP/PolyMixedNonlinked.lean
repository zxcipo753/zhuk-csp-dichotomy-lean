import ZhukCSP.PolyNonlinkedEquations
import ZhukCSP.PolyMixedTables

namespace ZhukCSP.PolyCoordinate

open Search PolyCheckTuple PolyIrreducibility PolyMixed

variable {k : Nat} {p dim : Fin k → Nat} [∀ i, Fact (p i).Prime]

def allValues (coords : ∀ i, Fin (dim i) → Scalar n d (p i)) (s : Fin n → Fin d) : Space p dim :=
  fun i => value (coords i) s

def solutionImage (coords : ∀ i, Fin (dim i) → Scalar n d (p i)) (qs : Input n d) (D : State n d) :=
  {x : Space p dim | ∃ s, NetworkSolution (listNetwork qs) D s ∧ allValues coords s = x}

theorem solutionImage_heap {w : Op (Fin d) (m+2)} (coords : ∀ i, Fin (dim i) → Scalar n d (p i))
    (qs : Input n d) (D : State n d) (cl : PolySolve.ClosedInput w qs) (dom : DomainsClosed (fun _ => w) D)
    (term : ∀ i j a b c, ((coords i j).variableIndex,a) ∈ D → ((coords i j).variableIndex,b) ∈ D →
      ((coords i j).variableIndex,c) ∈ D →
      (coords i j).read (w (Fin.cons a (Fin.cons c (fun _ : Fin m => b)))) =
        (coords i j).read a - (coords i j).read b + (coords i j).read c) :
    HeapClosed (solutionImage coords qs D) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  let a : Fin (m+2) → Fin n → Fin d := Fin.cons x (Fin.cons z (fun _ => y))
  have sat : ∀ j, NetworkSolution (listNetwork qs) D (a j) :=
    Fin.forall_fin_succ.mpr ⟨hx,Fin.forall_fin_succ.mpr ⟨hz,fun _ => hy⟩⟩
  let s v := w (fun j => a j v)
  refine ⟨s,⟨fun v => dom v _ (fun j => (sat j).1 v),fun r => cl _ (qs.get_mem r) _ (fun j => (sat j).2 r)⟩,?_⟩
  funext i j; let v := (coords i j).variableIndex
  have eqn : (fun l => a l v) = Fin.cons (x v) (Fin.cons (z v) (fun _ : Fin m => y v)) := by
    funext l; exact Fin.cases rfl (fun l => Fin.cases rfl (fun _ => rfl) l) l
  change (coords i j).read (w (fun l => a l v)) = _
  rw [eqn]; exact term i j _ _ _ (hx.1 _) (hy.1 _) (hz.1 _)

/-- One component query records feasibility for the empty product. Each
other query belongs to one prime block and to one of its coordinate masks. -/
def findMixed (coords : ∀ i, Fin (dim i) → Scalar n d (p i)) (sub : Subsolver n d)
    (qs : Input n d) (D : State n d) (root : Fin n) :=
  (check sub qs D (fun _ _ => true) root,fun i => findEquations (coords i) sub qs D root)

/-- The only masks issued by the learner are the empty restriction and
restrictions on selected coordinates within a single prime block. -/
def UsesMask (coords : ∀ i, Fin (dim i) → Scalar n d (p i)) (mask : Mask n d) :=
  mask = (fun _ _ => true) ∨ ∃ i I y, mask = selectMask (coords i) I y

theorem findMixed_queries (coords : ∀ i, Fin (dim i) → Scalar n d (p i)) (distinct : Function.Injective p)
    (sub : Subsolver n d) (qs : Input n d) (D : State n d) (root : Fin n)
    (split : PolyNonlinked.canSplit qs D root = true) (heap : HeapClosed (solutionImage coords qs D))
    (ok : ∀ mask, UsesMask coords mask → ∀ a, (root,a) ∈ D → let E := part qs D mask (root,a)
      sub qs E = true ↔ Sat qs E) (x : Space p dim) :
    let ans := findMixed coords sub qs D root
    (ans.1 = true ∧ ∀ i, ∃ rs ∈ ans.2 i, Gaussian.Satisfies rs (x i)) ↔ x ∈ solutionImage coords qs D := by
  classical
  let U : Finset (Space p dim) := Finset.univ.filter (fun x => x ∈ solutionImage coords qs D)
  have eqn : (U : Set (Space p dim)) = solutionImage coords qs D := by ext; simp [U]
  have hU : HeapClosed (↑U : Set (Space p dim)) := eqn.symm ▸ heap
  have proj i : (blockRows U i : Set (Points (p i) (dim i))) = image (coords i) qs D := by
    ext y; constructor
    · intro h; obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨s,hs,rfl⟩ := (Finset.mem_filter.mp hz).2; exact ⟨s,hs,rfl⟩
    · rintro ⟨s,hs,rfl⟩; exact Finset.mem_image.mpr ⟨allValues coords s,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,⟨s,hs,rfl⟩⟩,rfl⟩
  change (_ ∧ _) ↔ x ∈ solutionImage coords qs D
  rw [← eqn]; change (_ ∧ _) ↔ x ∈ U
  rw [product_of_heap distinct U hU x]
  apply and_congr
  · obtain ⟨ou,nf,_⟩ := PolyNonlinked.split_spec split
    have full := check_iff (D := D) (fun _ _ => true) root nf ou (ok _ (Or.inl rfl))
    simp only [pinned,Finset.filter_true] at full
    exact full.trans ⟨fun ⟨s,hs⟩ => ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,hs,rfl⟩⟩,
      fun ⟨u,hu⟩ => by obtain ⟨s,hs,_⟩ := (Finset.mem_filter.mp hu).2; exact ⟨s,hs⟩⟩
  · apply forall_congr'; intro i
    have hb := block_heap U hU i
    rw [proj] at hb
    have res := findEquations_spec (coords i) sub qs D root split hb (fun I y => ok _ (Or.inr ⟨i,I,y,rfl⟩)) (x i)
    exact res.trans (Set.ext_iff.mp (proj i).symm _)

theorem findMixed_spec (coords : ∀ i, Fin (dim i) → Scalar n d (p i)) (distinct : Function.Injective p)
    (sub : Subsolver n d) (qs : Input n d) (D : State n d) (root : Fin n)
    (split : PolyNonlinked.canSplit qs D root = true) (heap : HeapClosed (solutionImage coords qs D))
    (ok : ∀ mask a, (root,a) ∈ D → let E := part qs D mask (root,a)
      sub qs E = true ↔ Sat qs E) (x : Space p dim) :
    let ans := findMixed coords sub qs D root
    (ans.1 = true ∧ ∀ i, ∃ rs ∈ ans.2 i, Gaussian.Satisfies rs (x i)) ↔ x ∈ solutionImage coords qs D :=
  findMixed_queries coords distinct sub qs D root split heap (fun mask _ => ok mask) x

end ZhukCSP.PolyCoordinate
