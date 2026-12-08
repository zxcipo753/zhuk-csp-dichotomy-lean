import ZhukCSP.LocalStarGroupCharts

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m}

/-- A chain of n equal differences starting at b and ending at x. It is
defined in the original algebra using only the single four-place relation. -/
def StarGroupData.multiple (D : StarGroupData X) : Nat → X → X → X → Prop
  | 0, _, b, x => x=b
  | n+1, a, b, x => ∃ y, D.multiple n a b y ∧ D.rel x y a b

theorem StarGroupData.multiple_closed (D : StarGroupData X) (n) (a b x : Tuple X (m+2))
    (r : ∀ i, D.multiple n (a i) (b i) (x i)) : D.multiple n (X.op a) (X.op b) (X.op x) := by
  induction n generalizing a b x with
  | zero => exact congrArg X.op (funext r)
  | succ n ih =>
    choose y chain row using r
    exact ⟨X.op y,ih _ _ _ chain,D.closed _ _ _ _ row⟩

/-- Compute a pp-defined chain inside any one star block. In the forward
direction the intermediate witness is in this same block by support of
the last row. -/
theorem StarGroupData.multiple_chart (D : StarGroupData X) (u : X)
    (G : BridgeGroupChart {v : X // D.theta.r u v} (fun a b c d => D.rel a.val b.val c.val d.val))
    (n : Nat) (a b x : {v : X // D.theta.r u v}) :
    let _ := G.group; D.multiple n a.val b.val x.val ↔ x = n • (a-b) + b := by
  let _ := G.group
  induction n generalizing x with
  | zero => simpa only [StarGroupData.multiple,zero_nsmul,zero_add] using (Subtype.ext_iff (a1 := x) (a2 := b)).symm
  | succ n ih =>
    constructor
    · rintro ⟨v,chain,r⟩
      let y : {v : X // D.theta.r u v} := ⟨v,D.theta.trans x.property (D.support r).1⟩
      have eqn := (G.difference x y a b).mp r
      have ey := (ih y).mp chain
      rw [succ_nsmul]
      calc x = (a-b) + y := sub_eq_iff_eq_add.mp eqn
           _ = (n • (a-b) + (a-b)) + b := by rw [ey]; abel
    · intro eqn
      let y := n • (a-b) + b
      refine ⟨y.val,(ih y).mpr rfl,(G.difference x y a b).mpr ?_⟩
      rw [eqn,succ_nsmul]; dsimp only [y]; abel

theorem StarGroupData.multiple_refl (D : StarGroupData X) (n) (a : X) : D.multiple n a a a := by
  let u : {v : X // D.theta.r a v} := ⟨a,D.theta.refl _⟩
  obtain ⟨G⟩ := D.charts a
  let _ := G.group
  exact (D.multiple_chart a G n u u u).mpr (by simp)

/-- One unequal pair killed by n forces every star pair to be killed by n.
Irreducibility is used on the original carrier, across all the blocks. -/
theorem StarGroupData.uniform_multiple (D : StarGroupData X) {n : Nat}
    (apart : ∃ a b, D.multiple n a b b ∧ a ≠ b) {a b}
    (ab : D.theta.r a b) : D.multiple n a b b :=
  (D.star a b).mp ab (fun x y => D.multiple n x y y)
    ⟨fun _ x y h => D.multiple_closed n x y y h,fun e g h => e ▸ g ▸ h,
      fun x _ e => e ▸ D.multiple_refl n x,apart⟩

end ZhukCSP.Simplified

