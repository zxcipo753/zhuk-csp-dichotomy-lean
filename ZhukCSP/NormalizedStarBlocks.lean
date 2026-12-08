import ZhukCSP.BridgeEdgeCancellation
import ZhukCSP.DividingBridgeRigidity

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m}

theorem star_reverse {M : Alg S A} (θ : Congruence M) {a b} (h : congruenceStar θ a b) :
    congruenceStar θ b a := by
  intro R s
  apply h (fun x y => R y x)
  exact ⟨fun i x y w => s.closed i y x w,fun u v r => s.stable v u r,
    fun _ _ r => s.contains _ _ (θ.symm r),by
      obtain ⟨x,y,xy,n⟩ := s.strict; exact ⟨y,x,xy,fun e => n (θ.symm e)⟩⟩

def congruenceBlock (θ : Congruence (algebra X)) (a : X) : Subalg X where
  elts := {b | θ.r a b}
  live := ⟨a,θ.refl a⟩
  closed := fun s x h => (X.special.1.2.1 a) ▸ θ.compat s (fun _ => a) x h

theorem star_le_optimal (irr : IrreducibleCongruence (equalityCongruence (algebra X)))
    (nonrigid : ¬ RigidDiagonal (equalityCongruence (algebra X))) {a b}
    (h : congruenceStar (equalityCongruence (algebra X)) a b) : (optimalCongruence irr).r a b := by
  classical
  let Ω := optimalCongruence irr
  have apart : ∃ x y, Ω.r x y ∧ x ≠ y := by
    by_contra! eqn
    exact nonrigid eqn
  exact h Ω.r ⟨Ω.compat,fun u v r => u ▸ v ▸ r,fun _ _ e => e ▸ Ω.refl _,apart⟩

/-- A single normalized optimal bridge on the ambient algebra restricts to
a diagonal bridge on every subalgebra inside one optimal congruence block. -/
def restrict_diagonal_bridge (H : Bridge (equalityCongruence (algebra X)) (equalityCongruence (algebra X)))
    (irr : IrreducibleCongruence (equalityCongruence (algebra X))) (B : Subalg X)
    (diag : ∀ x y : B.alg, H.rel (x.val,x.val) (y.val,y.val)) :
    DiagonalBridge B.alg.op (fun a b : B.alg => congruenceStar (equalityCongruence (algebra X)) a.val b.val) where
  rel a b c d := (H.comp H.flip irr).rel (a.val,b.val) (c.val,d.val)
  closed := fun a b c d h => (H.comp H.flip irr).closed () (fun i => ((a i).val,(b i).val))
    (fun i => ((c i).val,(d i).val)) h
  diag a b := ⟨(b.val,b.val),diag a b,diag b b⟩
  identical {_ _} edge := (common_witness_square H irr).2 _ |>.mpr (edge _ H.left_extension)
  detects := fun h => Subtype.ext_iff.trans (((H.comp H.flip irr).detects h).trans Subtype.ext_iff.symm)
  symm := fun ⟨u,h,g⟩ => ⟨u,g,h⟩

/-- Lemma 86(1) on the quotient. The special WNU and the normalized
bridge give transitivity directly, even when the star has several blocks. -/
theorem nonrigid_star_congruence (irr : IrreducibleCongruence (equalityCongruence (algebra X)))
    (nonrigid : ¬ RigidDiagonal (equalityCongruence (algebra X))) :
    ∃ θ : Congruence (algebra X), ∀ a b, θ.r a b ↔ congruenceStar (equalityCongruence (algebra X)) a b := by
  let T := equalityCongruence (algebra X)
  let Ω := optimalCongruence irr
  obtain ⟨H,_,diag⟩ := exists_optimal_bridge irr
  have trans {a b c : X} (ab : congruenceStar T a b) (bc : congruenceStar T b c) : congruenceStar T a c := by
    let B := congruenceBlock Ω a
    let x : B.alg := ⟨a,Ω.refl a⟩
    let y : B.alg := ⟨b,star_le_optimal irr nonrigid ab⟩
    let z : B.alg := ⟨c,Ω.trans y.property (star_le_optimal irr nonrigid bc)⟩
    let F := restrict_diagonal_bridge H irr B (fun r s => (diag _ _).mpr (Ω.trans (Ω.symm r.property) s.property))
    exact bridge_support_transitive B.alg.special F (fun s u v h => (star_strict irr).closed s _ _ h)
      (fun t => (star_strict irr).contains t.val t.val rfl) (fun h => star_reverse T h) (a := x) (b := y) (c := z) ab bc
  exact ⟨{ r := congruenceStar T
           iseqv := ⟨fun x => (star_strict irr).contains x x rfl,fun h => star_reverse T h,trans⟩
           compat := (star_strict irr).closed },fun _ _ => Iff.rfl⟩

end ZhukCSP.Simplified

