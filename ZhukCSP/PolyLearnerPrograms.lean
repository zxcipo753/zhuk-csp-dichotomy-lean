import ZhukCSP.PolyOracleEquations

namespace ZhukCSP.PolyMeter

open Program PolyCoordinate PolyMixed Gaussian

variable {p N : Nat} [Fact p.Prime]

def sweepStep (test : Finset (Fin N) → Points p N → Program Q Bool) (s : Sweep p N) (j : Fin N) :
    Program Q (Sweep p N) := do
  let on := test (insert j s.free)
  match ← findMissing on (0 :: (List.finRange N).map (fun a => Pi.single a 1)) with
  | none => return ⟨insert j s.free,s.rows⟩
  | some t =>
    let r ← equation on t
    return ⟨s.free,r :: s.rows⟩

def sweep (test : Finset (Fin N) → Points p N → Program Q Bool) : Program Q (Option (List (Row (ZMod p) N))) := do
  if ← test ∅ 0 then
    let s ← fold (sweepStep test) (List.finRange N) ⟨∅,[]⟩
    return some s.rows
  else return none

theorem sweep_value (o : Q → Bool) (test : Finset (Fin N) → Points p N → Program Q Bool) :
    value o (sweep test) = learnAll (fun I x => value o (test I x)) := by
  have step s j : value o (sweepStep test s j) = advance (fun I x => value o (test I x)) s j := by
    simp only [sweepStep,advance,missAt,value_bind,missing_value]
    split <;> rename_i h <;> rw [h] <;> simp only [value_pure,value_bind,equation_value]
  simp only [sweep,value_bind,learnAll]
  split <;> simp [step]

theorem sweep_fits {ok : Q → Prop} (test : Finset (Fin N) → Points p N → Program Q Bool)
    (h : ∀ I x, Fits ok 0 c (test I x)) :
    Fits ok 0 (c+N*((N+1)*c+N*p*c)) (sweep test) := by
  have step s j : Fits ok 0 ((N+1)*c+N*p*c) (sweepStep test s j) := by
    unfold sweepStep
    apply Fits.bind (b := 0) (b' := 0)
    · simpa only [List.length_cons,List.length_map,List.length_finRange] using
        missing_fits (test (insert j s.free)) (0 :: (List.finRange N).map (fun a => Pi.single a 1)) (fun _ _ => h ..)
    · intro opt; cases opt with
      | none => constructor
      | some t => exact (equation_fits _ t (h _)).bind (b' := 0) (q' := 0) (fun _ => Fits.result _)
  unfold sweep
  apply (h ∅ 0).bind (b' := 0)
  intro yes; cases yes with
  | false => constructor
  | true =>
    have bound := fits_fold (sweepStep test) (List.finRange N) ⟨∅,[]⟩ (fun s j _ => step s j)
    have packaged := bound.bind
      (b' := 0) (q' := 0) (f := fun s => pure (some s.rows)) (fun _ => Fits.result _)
    simp only [List.length_finRange,Nat.mul_zero,Nat.add_zero] at packaged
    exact packaged

variable {k : Nat} {prime dim : Fin k → Nat} [∀ i, Fact (prime i).Prime]

def recover (test : Space prime dim → Program Q Bool) (t : Space prime dim) : Program Q (Option (Learned prime dim)) :=
  scan (fun i => do
    let row ← equation (fun z => test (Function.update t i z)) (t i)
    if ∃ j, row.coeff.get j ≠ 0 then return some ⟨i,row⟩ else return none) (List.finRange k)

theorem recover_value (o : Q → Bool) (test : Space prime dim → Program Q Bool) (t) :
    value o (recover test t) = discover (fun x => value o (test x)) t := by
  simp only [recover,value_scan,discover]
  congr 1; funext i
  rw [value_bind,equation_value]; unfold learn; split <;> simp_all

theorem recover_fits {ok : Q → Prop} (test : Space prime dim → Program Q Bool) (t)
    (h : ∀ x, Fits ok 0 c (test x)) (dims : ∀ i, dim i ≤ width) (pr : ∀ i, prime i ≤ bound) :
    Fits ok 0 (k*(width*bound*c)) (recover test t) := by
  apply (fits_scan (b := 0) (c := width*bound*c) _ _ _).mono (by simp) (by simp)
  intro i _
  have eqn := equation_fits (fun z => test (Function.update t i z)) (t i) (fun _ => h _)
  apply (eqn.mono (by rfl) (Nat.mul_le_mul_right c (Nat.mul_le_mul (dims i) (pr i)))).bind (b' := 0) (q' := 0)
  intro row; split <;> constructor

end ZhukCSP.PolyMeter
