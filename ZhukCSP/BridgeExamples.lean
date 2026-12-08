import ZhukCSP.SelfBridgeLabel

namespace ZhukCSP

def equalityCongruence (M : Alg S A) : Congruence M where
  toSetoid := ⊥
  compat s _x _y h := congrArg (M.op s) (funext h)

/-- Over a prime field, a compatible relation strictly extending equality
and containing every diagonal pair already contains the whole plane. -/
theorem prime_equality_star (p m : Nat) [Fact p.Prime]
    (hi : Idempotent (sumOp (K := ZMod p) (m+2))) :
    ∀ a b, congruenceStar (equalityCongruence (singleAlg (sumOp (K := ZMod p) (m+2)))) a b := by
  intro a b Q h
  have diag (x : ZMod p) := h.contains x x rfl
  have heap {a b c d e f : ZMod p} (h1 : Q a b) (h2 : Q c d) (h3 : Q e f) :
      Q (a-c+e) (b-d+f) := by
    rw [← sum_heap_minor m hi,← sum_heap_minor m hi]
    apply h.closed () _ _
    exact Fin.forall_fin_succ.mpr ⟨h1,Fin.forall_fin_succ.mpr ⟨h3,fun _ => h2⟩⟩
  obtain ⟨x,y,hxy,ne⟩ := h.strict
  let U := {c : ZMod p | Q c 0}
  have cl : IsSubuniverse (singleAlg (sumOp (m+2))) U := by
    intro s z hz; change Q (sumOp (m+2) z) 0
    exact (hi 0) ▸ h.closed s z (fun _ => 0) hz
  have xy : x-y ∈ U := by simpa [U] using heap hxy (diag y) (diag 0)
  have full := prime_sum_subuniverse_full p m hi cl (diag 0) xy (sub_ne_zero.mpr ne)
  have hab : Q (a-b) 0 := (show a-b ∈ U from full.symm ▸ Set.mem_univ _)
  simpa using heap hab (diag 0) (diag b)

/-- An explicit full-diagonal self-bridge compares the differences of two
ordered pairs. Its off-diagonal witness is the pair (0,1). -/
def primeDifferenceBridge (p m : Nat) [Fact p.Prime] :
    let θ := equalityCongruence (singleAlg (sumOp (K := ZMod p) m))
    Bridge θ θ where
  rel x y := x.1 - x.2 = y.1 - y.2
  closed := by
    intro s x y h
    change (∑ i, (x i).1) - (∑ i, (x i).2) = (∑ i, (y i).1) - ∑ i, (y i).2
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun i _ => h i)
  stableL := by rintro x x' y ⟨h,g⟩ e; change x.1 = x'.1 at h; change x.2 = x'.2 at g; simpa [← h,← g] using e
  stableR := by rintro x y y' ⟨h,g⟩ e; change y.1 = y'.1 at h; change y.2 = y'.2 at g; simpa [← h,← g] using e
  left_dom a b _ := ⟨(a,b),rfl⟩
  right_dom a b _ := ⟨(a,b),rfl⟩
  strictL := ⟨(0,1),(0,1),rfl,zero_ne_one⟩
  strictR := ⟨(0,1),(0,1),rfl,zero_ne_one⟩
  detects := by
    intro x y h; change (x.1 = x.2 ↔ y.1 = y.2)
    exact sub_eq_zero.symm.trans ((show (x.1-x.2=0) ↔ y.1-y.2=0 by rw [h]).trans sub_eq_zero)

theorem prime_bridge_diagonal (p m : Nat) [Fact p.Prime] (a b : ZMod p) :
    (primeDifferenceBridge p m).rel (a,a) (b,b) := by change a-a=b-b; simp

/-- The two witnesses used in prime-label lifting can genuinely be disjoint.
Boolean meet times ternary parity has a proper binary absorber. Its displayed
old zero-label witness is outside the absorber and the displayed witness
inside it has nonzero label. -/
theorem parity_bridge_recovery :
    let w := prodOp (fun x : Tuple Bool 3 => x 0 && x 1 && x 2) (sumOp (K := ZMod 2) 3)
    let C : Set (Bool × ZMod 2) := {x | x.1 = false}
    BinaryAbsorbs (singleAlg w) C ∧ ((true,0) : Bool × ZMod 2) ∉ C ∧
      ((false,1) : Bool × ZMod 2) ∈ C ∧ ∃ x ∈ C, x.2 = 0 := by
  intro w C
  let t : Term (oneOpSig 3) (Fin 2) := .app () ![.var 0,.var 0,.var 1]
  have abs : BinaryAbsorbs (singleAlg w) C := by
    refine ⟨by decide,Set.subset_univ _,?_,fun _ _ _ => trivial,t,?_⟩
    · intro s x h; change Fin 3 → Bool × ZMod 2 at x; change ((x 0).1 && (x 1).1 && (x 2).1) = false
      rw [show (x 0).1 = false from h (0 : Fin 3)]; rfl
    · intro x j _ h
      change ((x 0).1 && (x 0).1 && (x 1).1) = false
      fin_cases j
      · rw [show (x 1).1 = false from h 1 (by decide)]; simp
      · rw [show (x 0).1 = false from h 0 (by decide)]; rfl
  have hi : Idempotent (sumOp (K := ZMod 2) 3) := by
    intro a
    simp only [sumOp,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    rw [show (3 : Nat) = 2 + 1 from rfl,add_nsmul,one_nsmul,two_nsmul,ZModModule.add_self,zero_add]
  refine ⟨abs,by decide,rfl,?_⟩
  obtain ⟨x,h0,hc⟩ := prime_zero_lifts_absorbing_box (I := Unit) (M := singleAlg w) 2 1 hi
    (N := fun _ => singleAlg w) (f := fun _ => id) (fun _ _ _ => rfl) (fun _ => ⟨2,abs⟩)
    (label := Prod.snd) (fun _ _ => rfl) ⟨(true,0),rfl⟩ ⟨(false,1),fun _ => rfl⟩
  exact ⟨x,hc (),h0⟩

end ZhukCSP
