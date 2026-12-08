import ZhukCSP.FourTypes
import ZhukCSP.LinearLifting

namespace ZhukCSP.PolyLinear

/-- A full finite product presentation of a quotient, allowing repeated primes.
Surjectivity is joint across the chosen coordinates. -/
structure Chart (w : Op A m) where
  I : Type
  [finiteI : Fintype I]
  p : I → Nat
  prime : ∀ i, (p i).Prime
  read : A → (i : I) → ZMod (p i)
  onto : Function.Surjective read
  law : ∀ x i, read (w x) i = ∑ j, read (x j) i

attribute [instance] Chart.finiteI

structure Coordinate (w : Op A m) where
  p : Nat
  prime : p.Prime
  read : A → ZMod p
  onto : Function.Surjective read
  law : ∀ x, read (w x) = ∑ j, read (x j)

theorem Coordinate.prime_le [Fintype A] (f : Coordinate (A := A) w) : f.p ≤ Fintype.card A := by
  let _ : Fact f.p.Prime := ⟨f.prime⟩
  simpa using Fintype.card_le_of_surjective f.read f.onto

def Chart.coord (C : Chart w) (i : C.I) : Coordinate w := by
  classical
  exact ⟨C.p i,C.prime i,fun a => C.read a i,fun z => by
    obtain ⟨a,h⟩ := C.onto (Function.update 0 i z)
    exact ⟨a,by simpa using congrFun h i⟩,fun x => C.law x i⟩

def Chart.kernel (C : Chart w) : Congruence (singleAlg w) where
  toSetoid := Setoid.ker C.read
  compat := fun _ x y h => funext fun i => (C.law x i).trans
    ((Finset.sum_congr rfl (fun j _ => congrFun (h j) i)).trans (C.law y i).symm)

def intersection (w : Op A m) : Congruence (singleAlg w) where
  r a b := ∀ f : Coordinate w, f.read a = f.read b
  iseqv := ⟨fun _ _ => rfl,fun h f => (h f).symm,fun h k f => (h f).trans (k f)⟩
  compat := fun _ x y h f => (f.law x).trans
    ((Finset.sum_congr rfl (fun j _ => h j f)).trans (f.law y).symm)

theorem intersection_le (C : Chart w) {a b} (h : (intersection w).r a b) : C.kernel.r a b :=
  funext (fun i => h (C.coord i))

/-- The same ternary term reads as the additive heap in every prime coordinate. -/
theorem Coordinate.heap {w : Op A (m+2)} (f : Coordinate w) (hw : Idempotent w) (x y z : A) :
    f.read (w (Fin.cons x (Fin.cons z (fun _ => y)))) = f.read x - f.read y + f.read z := by
  have idp : Idempotent (sumOp (K := ZMod f.p) (m+2)) := by
    rintro _ 
    rename_i b
    obtain ⟨a,rfl⟩ := f.onto b
    exact (f.law (fun _ => a)).symm.trans (congrArg f.read (hw a))
  rw [f.law]
  convert sum_heap_minor m idp (f.read x) (f.read y) (f.read z) using 1
  simp [sumOp,Fin.sum_univ_succ]

/-- A coordinate that separates two points in a joint fibre is independent
of all the old coordinates. -/
theorem independent {w : Op A (m+2)} (hw : Idempotent w) (C : Chart w) (f : Coordinate w)
    {a b} (e : C.read a = C.read b) (ne : f.read a ≠ f.read b) :
    ∀ u z, ∃ x, C.read x = u ∧ f.read x = z := by
  let _ : Fact f.p.Prime := ⟨f.prime⟩
  let R u z := ∃ x, C.read x = u ∧ f.read x = z
  have total u : ∃ z, R u z := by obtain ⟨x,rfl⟩ := C.onto u; exact ⟨_,x,rfl,rfl⟩
  rcases prime_graph_or_full f.p R total (by
    rintro _ _ _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩ ⟨z,rfl,rfl⟩
    exact ⟨_,funext (fun i => (C.coord i).heap hw x y z),f.heap hw x y z⟩) with full | ⟨g,k,graph⟩
  · exact full
  · exact (ne (((graph _ _).mp ⟨a,rfl,rfl⟩).trans
      (e ▸ ((graph _ _).mp (show R (C.read b) (f.read b) from ⟨b,rfl,rfl⟩))).symm)).elim

def Chart.extend (C : Chart w) (f : Coordinate w) (h : ∀ u z, ∃ x, C.read x = u ∧ f.read x = z) :
    Chart w where
  I := Option C.I
  p := Option.elim' f.p C.p
  prime i := by cases i with | none => exact f.prime | some i => exact C.prime i
  read x i := match i with | none => f.read x | some j => C.read x j
  onto y := by
    obtain ⟨x,hx,hz⟩ := h (fun i => y (some i)) (y none)
    exact ⟨x,funext (fun i => by cases i with | none => exact hz | some j => exact congrFun hx j)⟩
  law x i := by cases i with | none => exact f.law x | some j => exact C.law x j

def trivialChart (w : Op A m) [Nonempty A] : Chart w where
  I := Empty
  p := Empty.elim
  prime i := nomatch i
  read _ i := nomatch i
  onto _ := ⟨Classical.ofNonempty,Subsingleton.elim ..⟩
  law _ i := nomatch i

/-- Minimize the number of identified ordered pairs. A missing independent
coordinate would give a full product presentation with strictly fewer pairs. -/
theorem least_chart [Fintype A] [Nonempty A] {w : Op A (m+2)} (hw : Idempotent w) :
    ∃ C : Chart w, ∀ a b, C.kernel.r a b ↔ (intersection w).r a b := by
  classical
  let pairs (C : Chart w) := (Finset.univ : Finset (A × A)).filter (fun t => C.read t.1 = C.read t.2)
  let P k := ∃ C : Chart w, (pairs C).card = k
  have ex : ∃ k, P k := ⟨_,trivialChart w,rfl⟩
  obtain ⟨C,hC⟩ := Nat.find_spec ex
  refine ⟨C,fun a b => ⟨fun e f => ?_,intersection_le C⟩⟩
  by_contra ne
  let B := C.extend f (independent hw C f e ne)
  have sub : pairs B ⊆ pairs C := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,funext (fun i =>
      congrFun (Finset.mem_filter.mp ht).2 (some i))⟩
  have lt : (pairs B).card < (pairs C).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨sub,fun eqn => ?_⟩
    have old : (a,b) ∈ pairs C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
    exact ne (congrFun (Finset.mem_filter.mp (eqn.symm ▸ old : (a,b) ∈ pairs B)).2 none)
  exact Nat.find_min ex (lt.trans_le hC.le) ⟨B,rfl⟩

end ZhukCSP.PolyLinear
