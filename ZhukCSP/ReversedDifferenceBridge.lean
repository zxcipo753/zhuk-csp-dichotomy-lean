import ZhukCSP.CommonClassLifts
import ZhukCSP.PCLinearSeparation

namespace ZhukCSP.Simplified.ReversedDifference

abbrev K := ZMod 3
abbrev w := sumOp (K := K) 4
abbrev theta := equalityCongruence (singleAlg w)

theorem special : SpecialWNU w := by
  apply special_sum_of_idempotent 2
  intro x
  simp only [sumOp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (4 : ZMod 3) * x = x
  rw [show (4 : ZMod 3) = 1 from by decide,one_mul]

theorem full_star (a b : K) : congruenceStar theta a b := prime_equality_star 3 2 special.1.2.1 a b

theorem irreducible : IrreducibleCongruence theta := ⟨0,1,full_star _ _,zero_ne_one⟩

/-- Reverse the second ordered pair in the prime-difference bridge. -/
def bridge : Bridge theta theta where
  rel x y := x.1 - x.2 = y.2 - y.1
  closed := by
    intro s x y h
    change (∑ i, (x i).1) - (∑ i, (x i).2) = (∑ i, (y i).2) - ∑ i, (y i).1
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun i _ => h i)
  stableL := by rintro _ _ _ ⟨e,f⟩ h; change _ = _ at e f; simpa only [← e,← f] using h
  stableR := by rintro _ _ _ ⟨e,f⟩ h; change _ = _ at e f; simpa only [← e,← f] using h
  left_dom := fun a b _ => ⟨(b,a),rfl⟩
  right_dom := fun a b _ => ⟨(b,a),rfl⟩
  strictL := ⟨(0,1),(1,0),rfl,zero_ne_one⟩
  strictR := ⟨(1,0),(0,1),rfl,zero_ne_one⟩
  detects := by
    intro x y h
    change (x.1 = x.2 ↔ y.1 = y.2)
    exact sub_eq_zero.symm.trans ((show x.1-x.2 = 0 ↔ y.2-y.1 = 0 by rw [h]).trans (sub_eq_zero.trans eq_comm))

theorem symmetric (x y : K × K) : bridge.rel x y ↔ bridge.rel y x := by
  change x.1 - x.2 = y.2 - y.1 ↔ y.1 - y.2 = x.2 - x.1
  constructor <;> intro h <;> exact sub_eq_sub_iff_add_eq_add.mpr (by
    have e := sub_eq_sub_iff_add_eq_add.mp h
    simpa only [add_comm] using e)

theorem full_projections : (∀ a b : K, bridge.rel (a,a) (b,b)) ∧
    (∀ x : K × K, ∃ y, bridge.rel x y) ∧ ∀ y : K × K, ∃ x, bridge.rel x y :=
  ⟨fun a b => by change a-a = b-b; simp,fun p => ⟨p.swap,rfl⟩,fun p => ⟨p.swap,rfl⟩⟩

/-- An equal-difference relation contains every pair related to itself in any
coordinate chart. This symmetric bridge on the full star omits such a tuple. -/
theorem no_difference_chart {G : Type*} [Sub G] (f : K → G) :
    ¬ ∀ a b c d, bridge.rel (a,b) (c,d) ↔ f a - f b = f c - f d := by
  intro all
  have bad := (all 1 0 1 0).mpr rfl
  exact (by decide : (1 : ZMod 3)-0 ≠ 0-1) bad

/-- The normalization used in the proof of Lemma 7 restores the ordinary
difference relation on this example. -/
theorem square_is_difference (x y : K × K) :
    (bridge.comp bridge.flip irreducible).rel x y ↔ x.1-x.2 = y.1-y.2 :=
  ⟨fun ⟨_,e,g⟩ => e.trans g.symm,fun e => ⟨x.swap,rfl,e.symm⟩⟩

end ZhukCSP.Simplified.ReversedDifference

