import ZhukCSP.PolyRoundProgram
import ZhukCSP.PolyFrameSize

namespace ZhukCSP.PolyMeter

open Search Program PolyLaws PolyLaws.Parameters PolyIrreducibility PolyWeakening PolySolve PolyMixed
variable {w : Op (Fin d) (m+2)} {D : State n d} {P : Parameters w D}

def separatedCalls (B : Nat) := (B+B)+(B+B*(B+B*((B+1)*B+B*B*B))+B*(B*B))

def roundCalls (B : Nat) := 1+(B+1)*(B*(1+B))+(1+B)+separatedCalls B

theorem regular_fits {ok : Query n d → Prop} (W : Input n d) (w : Op (Fin d) (m+2)) (D : State n d)
    (pin : ∀ z ∈ D, ok (query W D z.1,PolyProjection.queryDom (PolyProjection.pairs W D) D z.1 z.2))
    (weak : ∀ z ∈ D, ok (every w D W,pinAt D z)) :
    Fits ok 0 (D.card+D.card) (regular w W D) := by
  unfold regular; dsimp only; split
  · constructor
  · apply Fits.bind (b := 0) (b' := 0)
    · simpa only [projected,Nat.mul_one] using domainFilter_fits D _ (fun z h => request_fits _ (pin z h))
    · intro F; split
      · constructor
      · simpa only [simultaneous,Nat.mul_one] using domainFilter_fits D _ (fun z h => request_fits _ (weak z h))

theorem separated_fits {qs : Input n d} (s : ParameterState w D) (arity : ArityBound k qs)
    (g : Geometry (frameSize n qs.length d k) s) {M : Finset (Clause qs)}
    (le : M ⊆ pool w D qs) (t) :
    Fits (allowed n d k qs.length) 0 (separatedCalls (frameSize n qs.length d k)) (separated s.layout (network M) t) := by
  let B := frameSize n qs.length d k
  let W := network M
  have f := frame_bounds n qs.length d k
  have color : d ≤ B := (Nat.le_succ d).trans f.2.1
  have cap := (domain_slots D).trans f.1
  have sizes : W.length ≤ qs.length*scopeTables d k := (network_length M).trans ((Finset.card_le_card le).trans (pool_bound w D qs arity))
  have okW := pool_allowed w D arity le
  have regularBound := regular_fits (ok := allowed n d k qs.length) W w D
    (fun z _ => ⟨query_arity (frontier_arity arity M) D _,by
      simpa only [query,List.length_map] using (okW D).2⟩)
    (fun z _ => ⟨every_arity (frontier_arity arity M) w D,
      (every_length W w D (frontier_arity arity M)).trans (Nat.mul_le_mul_right _ sizes)⟩)
  unfold separated separatedCalls
  apply (regularBound.mono (by rfl) (Nat.add_le_add cap cap)).bind (b' := 0)
  intro E; split
  · constructor
  · split
    next u _ =>
      have fit := componentCut_fits s.layout W u t (fun _ _ _ => okW _) g.width g.prime
      apply (fit.mono (by rfl) _).bind (b' := 0) (q' := 0)
      · intro _; constructor
      · change _ ≤ B + B*(B+B*((B+1)*B+B*B*B)) + B*(B*B)
        apply (Nat.le_add_right _ _).trans' _
        gcongr
        exact g.blocks
    next =>
      let _ (i : Fin s.params.blocks) : Fact (s.params.p i).Prime := ⟨s.params.prime i⟩
      have dims i : s.params.dim i ≤ B := (Finset.single_le_sum (f := s.params.dim) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans g.dimension
      have fit := recover_fits (fun x => request (W,s.params.pin x)) t (fun _ => request_fits _ (okW _)) dims g.prime
      apply (fit.mono (by rfl) _).bind (b' := 0) (q' := 0)
      · intro row; cases row <;> constructor
      · simp only [Nat.mul_one]
        exact (Nat.mul_le_mul_right _ g.blocks).trans (Nat.le_add_left _ _)

theorem round_fits {qs : Input n d} (s : ParameterState w D) (arity : ArityBound k qs)
    (g : Geometry (frameSize n qs.length d k) s) : Fits (allowed n d k qs.length) 0
      (roundCalls (frameSize n qs.length d k)) (round s.layout qs) := by
  let B := frameSize n qs.length d k
  let I := pool w D qs
  have cap : I.card ≤ B := (pool_bound w D qs arity).trans (frame_bounds n qs.length d k).2.2.1
  have base := request_fits (qs,s.params.pin 0) (parent_allowed qs arity _)
  unfold round
  rw [roundCalls]
  change Fits _ 0 (1+(B+1)*(B*(1+B))+(1+B)+separatedCalls B) _
  apply (base.bind (b' := 0) (q' := (B+1)*(B*(1+B))+((1+B)+separatedCalls B)) _).mono (by rfl) (by omega)
  intro hit; cases hit
  case true => constructor
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    next => constructor
    next =>
      have init := prunePool_fits s.params (I.card+1) I cap (fun _ m _ => pool_allowed w D arity m _)
      apply (init.mono (by rfl) (Nat.mul_le_mul (Nat.add_le_add_right cap 1)
        (Nat.mul_le_mul_left B (Nat.add_le_add_left g.dimension 1)))).bind (b' := 0)
      intro M
      have sub : M ∩ I ⊆ I := Finset.inter_subset_right
      let W := network (M ∩ I)
      apply ((missingPoint_fits s.params W (fun _ => pool_allowed w D arity sub _)).mono (by rfl)
        (Nat.add_le_add_left g.dimension 1)).bind (b' := 0)
      intro opt; cases opt with
      | none => constructor
      | some t => exact separated_fits s arity g sub t

end ZhukCSP.PolyMeter
