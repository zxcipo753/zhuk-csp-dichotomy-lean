import ZhukCSP.PolyPaidProgram

namespace ZhukCSP.PolyMeter.Program

/-- A postcondition valid for all possible replies to the requests. -/
def Ensures (post : A → Prop) : Program Q A → Prop
  | .result a => post a
  | .spend _ k => Ensures post (k ())
  | .ask _ k => ∀ b, Ensures post (k b)

theorem Ensures.bind {pre : A → Prop} {post : B → Prop} {p : Program Q A}
    (h : Ensures pre p) (f : A → Program Q B) (hf : ∀ a, pre a → Ensures post (f a)) :
    Ensures post (p >>= f) := by
  induction p with
  | result a => exact hf a h
  | spend _ k ih => exact ih () h
  | ask _ k ih => exact fun b => ih b (h b)

theorem Within.bind_ensures {p : Program Q A} {f : A → Program Q B} (bits : Within b p)
    {post : A → Prop} (h : Ensures post p) (next : ∀ a, post a → Within c (f a)) :
    Within (b+c) (p >>= f) := by
  induction bits with
  | result a => exact (next a h).mono (Nat.le_add_left ..)
  | ask q _ ih => exact Within.ask q fun a => ih a (h a)
  | spend _ lim ih => exact Within.spend (ih h) (by omega)

theorem ensures_any (p : Program Q A) : Ensures (fun _ => True) p := by
  induction p with
  | result => trivial
  | spend _ _ ih => exact ih ()
  | ask q _ ih => exact ih

end ZhukCSP.PolyMeter.Program

namespace ZhukCSP.PolyMeter

open Program PolyCoordinate Gaussian
variable {p N : Nat} [Fact p.Prime]

private theorem atMostOne (test : Finset (Fin N) → Points p N → Program Q Bool) (s : Sweep p N) (j : Fin N) :
    Ensures (fun z => z.rows.length ≤ s.rows.length+1) (sweepStep test s j) := by
  unfold sweepStep
  apply Ensures.bind (ensures_any _) _; intro hit _; cases hit with
  | none => exact Nat.le_succ _
  | some t => apply Ensures.bind (ensures_any _) _; intro row _; exact le_rfl

theorem sweep_ensures (test : Finset (Fin N) → Points p N → Program Q Bool) :
    Ensures (fun rows => (rows.getD []).length ≤ N) (sweep test) := by
  have visitRows (js : List (Fin N)) (s : Sweep p N) :
      Ensures (fun z => z.rows.length ≤ s.rows.length+js.length) (fold (sweepStep test) js s) := by
    induction js generalizing s with
    | nil => exact le_rfl
    | cons j js ih =>
      unfold fold; apply Ensures.bind (atMostOne test s j) _; intro z add
      have weaker {q : Program Q (Sweep p N)} (bounded : Ensures (fun y => y.rows.length ≤ z.rows.length+js.length) q) :
          Ensures (fun y => y.rows.length ≤ s.rows.length+(j::js).length) q := by
        induction q with
        | result a => change a.rows.length ≤ _ at bounded; change a.rows.length ≤ s.rows.length+(js.length+1); omega
        | spend _ _ ih => exact ih () bounded
        | ask _ _ ih => exact fun b => ih b (bounded b)
      exact weaker (ih z)
  unfold sweep
  apply Ensures.bind (ensures_any _) _; intro found _; cases found with
  | false => exact Nat.zero_le _
  | true =>
    apply Ensures.bind (visitRows (List.finRange N) ⟨∅,[]⟩) _
    intro z hz; change z.rows.length ≤ N; simpa only [List.length_nil,Nat.zero_add,List.length_finRange] using hz

end ZhukCSP.PolyMeter
