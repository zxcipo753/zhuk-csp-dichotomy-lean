import ZhukCSP.PolyMeasuredRequests
import ZhukCSP.PolyTapePin

namespace ZhukCSP.PolyFieldTape

open Search PolyMeter PolyMeter.Program PolyLaws PolyLaws.Parameters PolyMixed PolyWeakening
variable {w : Op (Fin d) (m+2)} {D : State n d} {P : Parameters w D}
local instance (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩

abbrev FibreQuery (P : Parameters w D) := Input n d × Space P.p P.dim

def Coordinates.prepareQuery (c : Coordinates P) (q : FibreQuery P) : Query n d × Nat :=
  let result := c.pin q.2
  ((q.1,result.1),result.2)

def queryMissing (P : Parameters w D) (qs : Input n d) : Program (FibreQuery P) (Option (Space P.p P.dim)) :=
  findMissing (fun x => request (qs,x)) (probes P.p P.dim)

def queryDelete (P : Parameters w D) {qs : Input n d} (M : Finset (Clause qs)) :
    Program (FibreQuery P) (Finset (Clause qs)) := do
  let cs ← domainFilter M fun c => do
    if minimal M c then return (← queryMissing P (network (M.erase c))).isSome else return false
  match (ordered cs).head? with
  | some c => return M.erase c
  | none => return M

def queryRecover (P : Parameters w D) (qs : Input n d) (t : Space P.p P.dim) :
    Program (FibreQuery P) (Option (Learned P.p P.dim)) := recover (fun x => request (qs,x)) t

private theorem renMissing (f : FibreQuery P → R) (qs : Input n d) :
    rename f (queryMissing P qs) = findMissing (fun x => request (f (qs,x))) (probes P.p P.dim) :=
  rename_missing .. 

theorem fibreMissing_erase (c : Coordinates P) (qs : Input n d) :
    (translate c.prepareQuery (queryMissing P qs)).erase = (missingPoint P qs).erase := by
  rw [translate_erase,erase_eq_rename]
  simp only [renMissing,Coordinates.prepareQuery,c.pin_ok,missingPoint,rename_missing]; rfl

theorem fibreRecover_erase (c : Coordinates P) (qs : Input n d) (t : Space P.p P.dim) :
    (translate c.prepareQuery (queryRecover P qs t)).erase = (recover (fun x => request (qs,P.pin x)) t).erase := by
  rw [translate_erase,erase_eq_rename]
  simp only [queryRecover,rename_recover]
  congr 1; funext x
  change request (qs,(c.pin x).1) = request (qs,P.pin x)
  rw [c.pin_ok]

theorem fibreDelete_erase (c : Coordinates P) {qs : Input n d} (M : Finset (Clause qs)) :
    (translate c.prepareQuery (queryDelete P M)).erase = (eraseOne P M).erase := by
  let f := fun q : FibreQuery P => (c.prepareQuery q).1
  have requestEq (W : Input n d) (x : Space P.p P.dim) :
      request (f (W,x)) = rename id (request (W,P.pin x)) := by
    change request (W,(c.pin x).1) = request (W,P.pin x)
    rw [c.pin_ok]
  have small (W : Input n d) : rename f (queryMissing P W) = rename id (missingPoint P W) := by
    rw [renMissing,missingPoint,rename_missing]
    exact congrArg (fun g => findMissing g (probes P.p P.dim)) (funext (requestEq W))
  let g (a : Clause qs) : Program (FibreQuery P) Bool :=
    if minimal M a then do return (← queryMissing P (network (M.erase a))).isSome else pure false
  let h (a : Clause qs) : NetworkProgram n d Bool :=
    if minimal M a then do return (← missingPoint P (network (M.erase a))).isSome else pure false
  have same : (fun a => rename f (g a)) = fun a => rename id (h a) := by
    funext a; dsimp only [g,h]; split
    · rw [rename_bind,rename_bind,small]; rfl
    · rfl
  have filters : rename f (domainFilter M g) = rename id (domainFilter M h) := by
    simp only [domainFilter,rename_bind,rename_sample,same]; rfl
  rw [translate_erase,erase_eq_rename]
  unfold queryDelete eraseOne
  rw [rename_bind,rename_bind,filters]
  apply congrArg (fun k => rename id (domainFilter M h) >>= k)
  funext cs; cases (ordered cs).head? <;> rfl

private theorem missingCalls (qs : Input n d) :
    Fits (fun _ => True) 0 (1+P.totalDim) (queryMissing P qs) := by
  apply (missing_fits _ _ (fun x _ => request_fits (qs,x) trivial)).mono (by rfl)
  simp [probe_count,Parameters.totalDim]

theorem fibreMissing_bits (c : Coordinates P) (qs : Input n d) (bound : ∀ x, (c.pin x).2 ≤ cap) :
    Within ((1+P.totalDim)*cap) (translate c.prepareQuery (queryMissing P qs)) := by
  simpa using translate_within _ (missingCalls qs) c.prepareQuery (fun q => bound q.2)

theorem fibreRecover_bits (c : Coordinates P) (qs : Input n d) (t : Space P.p P.dim)
    (bound : ∀ x, (c.pin x).2 ≤ cap) (dims : ∀ i, P.dim i ≤ W) (pr : ∀ i, P.p i ≤ W) :
    Within ((P.blocks*(W*W))*cap) (translate c.prepareQuery (queryRecover P qs t)) := by
  have calls := recover_fits (ok := fun _ => True) (fun x => request (qs,x)) t
    (fun _ => request_fits _ trivial) dims pr
  simpa [queryRecover] using translate_within _ calls c.prepareQuery (fun q => bound q.2)

theorem fibreDelete_bits (c : Coordinates P) {qs : Input n d} (M : Finset (Clause qs)) (bound : ∀ x, (c.pin x).2 ≤ cap) :
    Within ((M.card*(1+P.totalDim))*cap) (translate c.prepareQuery (queryDelete P M)) := by
  have calls : Fits (fun _ => True) 0 (M.card*(1+P.totalDim)) (queryDelete P M) := by
    unfold queryDelete; apply Fits.bind (b := 0) (b' := 0) (q' := 0)
    · apply domainFilter_fits; intro z _; split
      · exact (missingCalls (P := P) _).bind (b' := 0) (q' := 0) (fun _ => Fits.result _)
      · constructor
    · intro cs; split <;> constructor
  simpa using translate_within _ calls c.prepareQuery (fun q => bound q.2)

end ZhukCSP.PolyFieldTape
