import ZhukCSP.PolyLearnerPrograms

namespace ZhukCSP.PolyMeter

open Search Program PolyLaws PolyIrreducibility PolyProjection PolyWeakening PolyCheckTuple PolyMixed

abbrev NetworkProgram (n d : Nat) (A : Type) := Program (Query n d) A

def domainFilter [Encodable A] [DecidableEq A] (D : Finset A) (f : A → Program Q Bool) :
    Program Q (Finset A) := do
  let on ← sample f (ordered D)
  return D.filter (fun a => on a)

theorem domainFilter_value [Encodable A] [DecidableEq A] (D : Finset A) (f : A → Program Q Bool) (o : Q → Bool) :
    value o (domainFilter D f) = D.filter (fun a => value o (f a)) := by
  simp only [domainFilter,value_bind,value_pure]
  apply Finset.filter_congr; intro a ha
  rw [sample_value o f _ (by simpa [ordered] using ha : a ∈ ordered D)]

theorem domainFilter_fits [Encodable A] [DecidableEq A] {ok : Q → Prop} (D : Finset A) (f : A → Program Q Bool)
    (h : ∀ a ∈ D, Fits ok 0 c (f a)) : Fits ok 0 (D.card*c) (domainFilter D f) := by
  unfold domainFilter
  have fit := sample_fits f (ordered D) (fun a ha => h a (by simpa [ordered] using ha))
  have fin := fit.bind (b' := 0) (q' := 0) (f := fun on => pure (D.filter fun a => on a)) (fun _ => Fits.result _)
  simpa only [ordered,Finset.length_sort,Nat.add_zero] using fin

def projected (qs : Input n d) (D : State n d) : NetworkProgram n d (State n d) :=
  let R := pairs qs D
  domainFilter D (fun z => request (query qs D z.1,queryDom R D z.1 z.2))

theorem projected_value (o : Query n d → Bool) (qs : Input n d) (D : State n d) :
    value o (projected qs D) = filterPins (Function.curry o) qs D :=
  domainFilter_value .. 

def simultaneous (w : Op (Fin d) m) (qs : Input n d) (D : State n d) : NetworkProgram n d (State n d) :=
  let Q := every w D qs
  domainFilter D (fun z => request (Q,pinAt D z))

theorem simultaneous_value (o : Query n d → Bool) (w : Op (Fin d) m) (qs : Input n d) (D : State n d) :
    value o (simultaneous w qs D) = checkEvery (Function.curry o) w qs D := domainFilter_value ..

def component (qs : Input n d) (D : State n d) (mask : Mask n d) (u : Fin n) : NetworkProgram n d Bool := do
  let hit ← scan (fun a => do
    if (u,a) ∈ D then
      if ← request (qs,part qs D mask (u,a)) then return some () else return none
    else return none) (List.finRange d)
  return hit.isSome

theorem component_value (o : Query n d → Bool) (qs : Input n d) (D : State n d) (mask) (u) :
    value o (component qs D mask u) = check (Function.curry o) qs D mask u := by
  simp only [component,value_bind,value_pure,value_scan,check]
  generalize List.finRange d = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : (u,a) ∈ D <;> cases test : o (qs,part qs D mask (u,a)) <;>
      simp [ha,test,Function.curry,List.findSome?,ih]

theorem request_fits {ok : Q → Prop} (a : Q) (h : ok a) : Fits ok 0 1 (request a) :=
  Fits.ask h (fun _ => Fits.result _) (by rfl)

theorem component_fits {ok : Query n d → Prop} (qs : Input n d) (D : State n d) (mask) (u)
    (h : ∀ a, (u,a) ∈ D → ok (qs,part qs D mask (u,a))) : Fits ok 0 d (component qs D mask u) := by
  unfold component
  apply (Fits.bind (b := 0) (b' := 0) (q := d) (q' := 0) _ (fun _ => Fits.result _))
  apply (fits_scan (b := 0) (c := 1) _ _ _).mono (by simp) (by simp)
  intro a _; split
  next ha => exact (request_fits _ (h a ha)).bind (b' := 0) (q' := 0) (fun b => by cases b <;> constructor)
  next => constructor

end ZhukCSP.PolyMeter
