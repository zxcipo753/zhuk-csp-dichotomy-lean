import ZhukCSP.PolyQuerySizes

namespace ZhukCSP.PolyMeter

open Search PolySolve PolyLaws PolyLaws.Parameters PolyPreprocess PolyGaussian PolyMixed PolyWeakening

variable {w : Op (Fin d) (m+2)} {D : State n d}
structure Geometry (B : Nat) (s : ParameterState w D) : Prop where
  blocks : s.params.blocks ≤ B
  dimension : s.params.totalDim ≤ B
  width : ∀ i, s.layout.width i ≤ B
  prime : ∀ i, s.params.p i ≤ B

theorem Geometry.cut {s z : ParameterState w D} (g : Geometry B s) (r : Learned s.params.p s.params.dim)
    (hit : s.cut r = some z) : Geometry B z := by
  let _ (i : Fin s.params.blocks) : Fact (s.params.p i).Prime := ⟨s.params.prime i⟩
  unfold ParameterState.cut at hit; dsimp only at hit
  split at hit
  next live =>
    cases hit; refine ⟨g.blocks,?_,g.width,g.prime⟩
    apply LE.le.trans _ g.dimension
    apply Finset.sum_le_sum; intro i _
    let P := s.params
    let ans := blockBuffer (fun i => parametrize (P.dim i) (cutRows r i))
    change ((ans i).get (live i)).dim ≤ P.dim i
    let _ : Fact (s.params.p i).Prime := ⟨s.params.prime i⟩
    apply dim_le (rs := cutRows r i)
    simpa only [ans,P,blockBuffer_eq] using (show (ans i).get (live i) ∈ ans i from (Option.some_get (live i)).symm)
  next => contradiction

def scale (d k : Nat) := (d+2)*(scopeTables d k)^2 + 2

def frameSize (n rows d k : Nat) := scale d k * (n+rows+1)

theorem frame_bounds (n rows d k : Nat) :
    let B := frameSize n rows d k
    n*d ≤ B ∧ d+1 ≤ B ∧ rows*scopeTables d k ≤ B ∧ 1 ≤ B := by
  let C := scopeTables d k
  have pos : 1 ≤ C := Nat.zero_lt_succ _
  have pos2 := Nat.one_le_pow 2 C pos
  have dc : d+2 ≤ scale d k := by
    have h := Nat.mul_le_mul_left (d+2) pos2; simp only [Nat.mul_one] at h; dsimp [scale,C] at *; omega
  have sc : C ≤ scale d k := by
    have x := Nat.le_mul_of_pos_right C pos
    have y := Nat.le_mul_of_pos_left (C^2) (Nat.zero_lt_succ (d+1))
    exact (show C ≤ C^2 by simpa [pow_two] using x).trans (y.trans (Nat.le_add_right _ 2))
  change _ ≤ scale d k * _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
  have all : scale d k ≤ frameSize n rows d k := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  refine ⟨?_,(Nat.le_succ _).trans (dc.trans all),?_,(by omega : 1 ≤ scale d k).trans all⟩
  · rw [Nat.mul_comm n]; exact Nat.mul_le_mul (by omega) (by omega)
  · rw [Nat.mul_comm rows]; exact Nat.mul_le_mul sc (by omega)

theorem initial_geometry (C : PolyPreprocess.Catalog d) {T : Template S (Fin d)} (cert : C.Valid T)
    (dom : DomainsClosed (fun _ => C.apply) D) (live : ∀ v, ∃ a, (v,a) ∈ D) (k rows) :
    let cols := columnsAt C.charts D
    let ok := lookup_exact C.charts cert.coordinates dom live
    let P := initial dom cols ok
    Geometry (frameSize n rows d k) (⟨P,initialLayout dom cols ok,initial_scalar_ok dom cols ok cert.special.1.2.1⟩ :
      ParameterState C.apply D) := by
  intro cols ok P
  have f := frame_bounds n rows d k
  refine ⟨(prime_count cols ok).trans f.2.1,?_,fun i => (List.length_filter_le ..).trans ((slot_count cols ok).trans f.1),?_⟩
  · exact (initial_dimension_log dom cols ok).trans ((Nat.mul_le_mul_left n (Nat.log2_le_self _)).trans f.1)
  · intro i; obtain ⟨⟨v,j⟩,h⟩ := modulus_witness cols i
    change (characteristics cols).get i ≤ _
    rw [← h]
    exact ((ok v).choose_spec.2.1 _ ((cols v).get_mem j)).2.1.trans
      ((show (fibre D v).card ≤ d by simpa using (fibre D v).card_le_univ).trans ((Nat.le_succ _).trans f.2.1))

end ZhukCSP.PolyMeter
