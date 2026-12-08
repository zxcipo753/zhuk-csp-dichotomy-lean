import ZhukCSP.FullLinearQuotients
import ZhukCSP.PrimeCoordinateRows

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m}

/-- Translating a prime coordinate makes the chosen domain value read zero
and preserves its kernel. The idempotent sum makes the translate a homomorphism. -/
def basedCoordinate (c : PrimeSumCoordinate X.op) (o : X) : PrimeSumCoordinate X.op where
  prime := c.prime
  primality := c.primality
  label a := c.label a - c.label o
  onto z := by obtain ⟨a,ha⟩ := c.onto (z + c.label o); exact ⟨a,by simp [ha]⟩
  hom := by
    rintro ⟨⟩ x
    have idem := (special_wnu_image X.special c.hom c.onto).1.2.1 (c.label o)
    change c.label (X.op x) - c.label o = ∑ k, (c.label (x k) - c.label o)
    rw [Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) (c.hom () x) idem.symm

/-- A finite system of coordinates for the quotient by the intersection
of all full-star linear congruences, with an origin in the image. -/
structure LinearQuotientChart (X : StrategyCarrier m) where
  Index : Type
  finite : Fintype Index
  coord : Index → PrimeSumCoordinate X.op
  origin : X
  zeroAt : ∀ i, (coord i).label origin = 0
  detects : ∀ a b, (∀ σ : Congruence (algebra X), FullStarLinear σ → σ.r a b) ↔
    ∀ i, (coord i).label a = (coord i).label b

noncomputable def linearQuotientChart (X : StrategyCarrier m) (o : X) : LinearQuotientChart X := by
  classical
  choose I fin c det using finite_full_linear_coordinates X
  exact ⟨I,fin,fun i => basedCoordinate (c i) o,o,fun i => sub_self _,fun a b => (det a b).trans
    (forall_congr' (fun i => (show (c i).label a = (c i).label b ↔
      (c i).label a - (c i).label o = (c i).label b - (c i).label o from sub_left_inj.symm)))⟩

namespace LinearQuotientChart

abbrev Labels (P : LinearQuotientChart X) := (i : P.Index) → ZMod (P.coord i).prime

def read (P : LinearQuotientChart X) (x : X) : P.Labels := fun i => (P.coord i).label x

theorem read_kernel (P : LinearQuotientChart X) (a b : X) :
    P.read a = P.read b ↔ (primeKernel X.op).r a b :=
  ⟨fun e => (full_linear_intersection a b).mp ((P.detects a b).mpr (congrFun e)),
   fun h => funext ((P.detects a b).mp ((full_linear_intersection a b).mpr h))⟩

theorem read_heap (P : LinearQuotientChart X) (a b c : X) :
    P.read (heapMinor X.op a b c) = P.read a - P.read b + P.read c := by
  funext i
  let z := P.coord i
  exact sum_label_heap (special_wnu_image X.special z.hom z.onto).1.2.1 z.hom a b c

/-- Realized labels form an additive subgroup. Individual prime labels
are surjective, whereas the joint label generally has a proper image. -/
def group (P : LinearQuotientChart X) : AddSubgroup P.Labels where
  carrier := Set.range P.read
  zero_mem' := ⟨P.origin,funext P.zeroAt⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨_,(P.read_heap a P.origin b).trans (by rw [show P.read P.origin = 0 from funext P.zeroAt,sub_zero])⟩
  neg_mem' := by
    rintro _ ⟨a,rfl⟩
    exact ⟨_,(P.read_heap P.origin a P.origin).trans (by simp [show P.read P.origin = 0 from funext P.zeroAt])⟩

def classOf (P : LinearQuotientChart X) (x : X) : P.group := ⟨P.read x,x,rfl⟩

/-- The group of realized labels has exactly the quotient's classes,
including the trivial quotient when there are no linear coordinates. -/
noncomputable def quotientEquiv (P : LinearQuotientChart X) :
    Quotient (primeKernel X.op).toSetoid ≃ P.group := by
  let f := Quotient.lift P.classOf (fun a b h => Subtype.ext ((P.read_kernel a b).mpr h))
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b; induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        exact fun e => Quotient.sound ((P.read_kernel a b).mp (congrArg Subtype.val e))
  · rintro ⟨_,a,rfl⟩; exact ⟨Quotient.mk _ a,rfl⟩

end LinearQuotientChart
end ZhukCSP.Simplified
