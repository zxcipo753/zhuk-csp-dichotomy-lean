import ZhukCSP.PolyInitialParameters
import ZhukCSP.PolyMixedNonlinked

namespace ZhukCSP.PolyLaws.Parameters

open Search PolyCoordinate PolyMixed PolyPreprocess

variable {w : Op (Fin d) (m+2)} {D : State n d}

abbrev Label (P : Parameters w D) := (v : Fin n) × (P.chart v).I

/-- Addresses in the original quotient product. After an equation is learned
these addresses still name the same scalar readings of domain values. -/
structure Layout (P : Parameters w D) where
  width : Fin P.blocks → Nat
  address : ∀ i, Fin (width i) → Label P
  modulus : ∀ i j, (P.chart (address i j).1).p (address i j).2 = P.p i
  covers : ∀ l : Label P, ∃ i j, address i j = l

def Layout.scalar {P : Parameters w D} (L : Layout P) (i : Fin P.blocks) (j : Fin (L.width i)) : Scalar n d (P.p i) :=
  let l := L.address i j
  ⟨l.1,fun a => if ha : (l.1,a) ∈ D then
    ZMod.ringEquivCongr (L.modulus i j) ((P.chart l.1).read ⟨a,ha⟩ l.2) else 0⟩

theorem Layout.scalar_read {P : Parameters w D} (L : Layout P) (i : Fin P.blocks)
    (j : Fin (L.width i)) {a : Fin d} (h : ((L.address i j).1,a) ∈ D) :
    (L.scalar i j).read a = ZMod.ringEquivCongr (L.modulus i j)
      ((P.chart (L.address i j).1).read ⟨a,h⟩ (L.address i j).2) := dite_eq_left h

def Layout.output {P : Parameters w D} (L : Layout P) (x : Space P.p P.dim) : Space P.p L.width :=
  fun i j => let l := L.address i j
             ZMod.ringEquivCongr (L.modulus i j) (P.eval x l.1 l.2)

theorem Layout.values_eq {P : Parameters w D} (L : Layout P) (s : DomainAssignment D) (x) :
    allValues L.scalar s.values = L.output x ↔ ∀ v, (P.chart v).read (s v) = P.eval x v := by
  have atSlot i j : (allValues L.scalar s.values i j = L.output x i j) ↔
      let l := L.address i j
      (P.chart l.1).read (s l.1) l.2 = P.eval x l.1 l.2 := by
    simp only [allValues,value,Layout.scalar,DomainAssignment.values,(s _).property,dite_true,Layout.output]
    exact (ZMod.ringEquivCongr (L.modulus i j)).injective.eq_iff
  constructor
  · intro same v; funext j
    obtain ⟨i,k,h⟩ := L.covers ⟨v,j⟩
    let property (l : Label P) := (P.chart l.1).read (s l.1) l.2 = P.eval x l.1 l.2
    exact (congrArg property h).mp ((atSlot i k).mp (congrFun (congrFun same i) k))
  · intro h; funext i j; exact (atSlot i j).mpr (congrFun (h _) _)

theorem Layout.image_iff {P : Parameters w D} (L : Layout P) (qs : Input n d) (x) :
    L.output x ∈ solutionImage L.scalar qs D ↔ P.Lifts qs x := by
  constructor
  · rintro ⟨s,⟨dom,rows⟩,eqn⟩
    let y : DomainAssignment D := fun v => ⟨s v,dom v⟩
    exact ⟨y,rows,(L.values_eq y x).mp eqn⟩
  · rintro ⟨y,rows,matchLabels⟩
    exact ⟨y.values,⟨fun v => (y v).property,rows⟩,(L.values_eq y x).mpr matchLabels⟩

theorem Layout.image_heap {P : Parameters w D} (L : Layout P) (qs : Input n d)
    (cl : PolySolve.ClosedInput w qs) (idem : Idempotent w) :
    HeapClosed (solutionImage L.scalar qs D) := by
  let _ (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩
  apply solutionImage_heap L.scalar qs D cl P.closed
  intro i j a b c ha hb hc
  let l := L.address i j
  let A : DomainAt D l.1 := ⟨a,ha⟩
  let B : DomainAt D l.1 := ⟨b,hb⟩
  let C : DomainAt D l.1 := ⟨c,hc⟩
  let op := domainOp P.closed l.1
  let f := (P.chart l.1).coord l.2
  let row : Fin (m+2) → DomainAt D l.1 := Fin.cons A (Fin.cons C (fun _ : Fin m => B))
  have point : (fun j => (row j).val) = Fin.cons a (Fin.cons c (fun _ : Fin m => b)) := by
    funext j; exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) j
  have eqn := f.heap (fun z => Subtype.ext (idem z.val)) A B C
  rw [← congrArg w point]
  change (L.scalar i j).read (op row).val = _
  rw [L.scalar_read i j (op row).property,L.scalar_read i j ha,L.scalar_read i j hb,L.scalar_read i j hc,
      ← map_sub,← map_add]
  exact congrArg (ZMod.ringEquivCongr (L.modulus i j)) eqn

def initialLayout (dom : DomainsClosed (fun _ => w) D) (cols : Fin n → ChartData d)
    (ok : ∀ v, ChartExact w (fibre D v) (cols v)) : Layout (initial dom cols ok) where
  width i := (group cols i).length
  address i j := (group cols i).get j
  modulus i j := beq_iff_eq.mp (List.mem_filter.mp ((group cols i).get_mem j)).2
  covers l := ⟨blockOf cols l,slot cols l,group_slot cols l⟩

end ZhukCSP.PolyLaws.Parameters
