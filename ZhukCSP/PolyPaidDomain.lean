import ZhukCSP.PolyScanAllowance
import ZhukCSP.PolyTapeDrive

namespace ZhukCSP.PolyMeter

open Search Program PolyLaws PolyLaws.Parameters PolyPreprocess PolySolve PolyWeakening PolyIrreducibility
variable {T : Template S (Fin d)}

def initialTape (C : PolyPreprocess.Catalog d) (cert : C.Valid T) {D : State n d}
    (dom : DomainsClosed (fun _ => C.apply) D) (live : ∀ v, ∃ a, (v,a) ∈ D) :
    PolyFieldTape.Coordinates (initialState C cert dom live).params :=
  PolyFieldTape.initialCoordinates dom (columnsAt C.charts D) (lookup_exact C.charts cert.coordinates dom live)

theorem initialTape_bounded (C : PolyPreprocess.Catalog d) (cert : C.Valid T) {D : State n d}
    (dom : DomainsClosed (fun _ => C.apply) D) (live : ∀ v, ∃ a, (v,a) ∈ D) (k rows) :
    (initialTape C cert dom live).Bounded (extent C k n rows) ((initialState C cert dom live).params.totalDim+1) := by
  let s := initialState C cert dom live
  have geo := initial_geometry C cert dom live k rows
  have room := tape_room C k n rows
  have dim (i) : s.params.dim i ≤ extent C k n rows :=
    (Finset.single_le_sum (f := s.params.dim) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (geo.dimension.trans (Nat.le_of_lt room))
  let _ (i : Fin s.params.blocks) : Fact (s.params.p i).Prime := ⟨s.params.prime i⟩
  exact ⟨fun i => .origin _ (dim i), fun _ => by
    change 0+(s.params.totalDim+1) ≤ _
    have z : s.params.totalDim ≤ frameSize n rows d k := geo.dimension
    omega, dim⟩

def paidDomain (C : PolyPreprocess.Catalog d) (cert : C.Valid T) (k : Nat) (qs : Input n d) (D : State n d) :
    NetworkProgram n d (DecisionStep n d) :=
  let width := extent C k n qs.length
  let z := cycle qs k D
  let stable := PolyBitScans.sameDomain z.1 D
  charge (z.2+stable.2) fun _ => do
    if ¬ stable.1 = true then return .reduce z.1
    let inhabited := PolyBitScans.live qs D
    charge inhabited.2 fun _ => do
     if live : inhabited.1 = true then
      let single := PolyBitScans.tiny D
      charge single.2 fun _ => do
       if single.1 then return .answer true
       let chart := residueCheck qs D
       charge (chart.2+Kernel.chart.schedule.bits width) fun _ => do
         match chart.1 with
         | some b => return .answer b
         | none =>
           let root := rootSearch qs D k
           charge (root.2+Kernel.graph.schedule.bits width) fun _ => do
           match root.1 with
           | some u => return .answer (← billed (Kernel.graph.schedule.bits width) (fun _ => component qs D (fun _ _ => true) u))
           | none =>
             let F ← measuredProjection qs k width D
             if F ≠ D then return .reduce F
             charge (Kernel.catalog.schedule.bits width) fun _ =>
               match pick D (lookup C.cuts) with
               | some c => pure (.reduce (side D c.move true))
               | none =>
                 if dom : ∀ v (x : Tuple (Fin d) (C.excessArity+2)), (∀ j, (v,x j) ∈ D) → (v,C.apply x) ∈ D then
                   let inhabitedD := of_decide_eq_true (Bool.and_eq_true_iff.mp ((PolyBitScans.live_ok qs D).symm.trans live)).1
                   let s := initialState C cert dom inhabitedD
                   tapeDrive qs k width (s.params.totalDim+1) s (initialTape C cert dom inhabitedD)
                 else pure (.answer false)
     else return .answer false

theorem domain_erase (C : PolyPreprocess.Catalog d) (cert : C.Valid T) (k : Nat) (qs : Input n d) (D : State n d) :
    (paidDomain C cert k qs D).erase = (domain C cert qs D).erase := by
  simp only [paidDomain,domain,erase_charge,cycle_result,PolyBitScans.sameDomain_ok,PolyBitScans.live_ok,PolyBitScans.tiny_ok]; split
  · rfl
  split
  next live =>
    split
    · rfl
    simp only [erase_charge,residue_result]
    cases Algorithm.tryCharts qs D (fieldCharts []) with
    | some => rfl
    | none =>
      simp only [erase_charge,rootSearch_result]
      cases (List.finRange n).find? (PolyNonlinked.canSplit qs D) with
      | some => simp only [erase_bind,erase_billed]
      | none =>
        simp only [erase_bind,projection_erase]
        congr 1; funext E; split
        · rfl
        rw [erase_charge]
        cases pick D (lookup C.cuts) with
        | some => rfl
        | none => dsimp only; split <;> first | rfl | apply tapeDrive_erase
  next => rfl

theorem paidDomain_value (o : Query n d → Bool) (C : PolyPreprocess.Catalog d) (cert : C.Valid T) (k qs D) :
    value o (paidDomain C cert k qs D) = domainRound C cert (Function.curry o) [] qs D := by
  rw [← value_erase,domain_erase,value_erase]; apply domain_value

end ZhukCSP.PolyMeter
