import ZhukCSP.PolyPaidDomain

namespace ZhukCSP.PolyMeter

open Search Program PolyLaws PolyLaws.Parameters PolyPreprocess PolySolve PolyWeakening PolyIrreducibility
variable {T : Template S (Fin d)}

def passBits (C : PolyPreprocess.Catalog d) (k n m : Nat) :=
  (9+(frameSize n m d k+1)*12)*allowance C k n m

theorem domain_within (C : PolyPreprocess.Catalog d) (cert : C.Valid T) (qs : Input n d) (D : State n d)
    (arity : ArityBound k qs) : Within (passBits C k n qs.length) (paidDomain C cert k qs D) := by
  let b := allowance C k n qs.length
  let linear := (frameSize n qs.length d k+1)*(12*b)
  let u := extent C k n qs.length
  have pay := instruction_le C k n qs.length
  have ok := parent_allowed qs arity D
  have cyc := (cycle_cost qs D arity).trans (cycle_le C _ qs D ok)
  have ch := chart_le C _ qs D ok
  let E := (cycle qs k D).1
  let test := (PolyBitScans.live qs D).2
  let small := (PolyBitScans.tiny D).2
  have gates := setup_scans C qs D E arity
  change _+test+small ≤ b at gates
  unfold paidDomain
  apply Within.spend (b := test+small+(7*b+linear))
  · dsimp only; split
    · constructor
    apply Within.spend (b := small+(7*b+linear))
    · split
      next h =>
       have live := (PolyBitScans.live_ok qs D).symm.trans h
       apply Within.spend (b := 7*b+linear)
       · split
         · constructor
         apply Within.spend (b := 5*b+linear)
         · change Within _ (match (residueCheck qs D).1 with | some _ => _ | none => _)
           cases (residueCheck qs D).1 with
           | some => constructor
           | none =>
             apply Within.spend (b := 4*b+linear)
             · change Within _ (match (rootSearch qs D k).1 with | some _ => _ | none => _)
               cases (rootSearch qs D k).1 with
               | some root =>
                 have tail : ∀ a : Bool, Within 0 (pure (DecisionStep.answer a) : NetworkProgram n d (DecisionStep n d)) := fun _ => .result _
                 exact ((within_billed (fun _ => component qs D (fun _ _ => true) root) (pay .graph) (component_local ..)).bind (c := 0) tail).mono (by dsimp [b]; omega)
               | none =>
                 apply (Within.bind (projection_within C _ qs D ok) (c := 2*b+linear) _).mono (by dsimp [b]; omega)
                 intro F; split
                 · constructor
                 apply Within.spend (b := linear)
                 · change Within _ (match pick D (lookup C.cuts) with | some _ => _ | none => _)
                   cases pick D (lookup C.cuts) with
                   | some => constructor
                   | none =>
                     dsimp only; split
                     next dom =>
                       let hab := of_decide_eq_true (Bool.and_eq_true_iff.mp live).1
                       let s := initialState C cert dom hab
                       have geo := initial_geometry C cert dom hab k qs.length
                       exact (tapeDrive_within C qs arity _ s _ geo (initialTape_bounded C cert dom hab _ _)).mono (Nat.mul_le_mul_right _ (Nat.add_le_add_right geo.dimension 1))
                     next => constructor
                 · have h := pay .catalog; dsimp [b]; omega
             · have h := root_le C _ qs D ok; dsimp [b]; omega
         · have h := pay .chart; dsimp only [b]; omega
       · dsimp only [small]; omega
      next => constructor
    · dsimp only [test]; omega
  · dsimp only [E,test,small] at gates ⊢
    dsimp only [passBits,linear,b]; simp only [Nat.add_mul,Nat.mul_assoc]
    dsimp only [linear,b] at cyc gates
    omega

theorem paidDomain_fits (C : PolyPreprocess.Catalog d) (cert : C.Valid T) (qs : Input n d) (D : State n d)
    (h : ArityBound k qs) : Fits (allowed n d k qs.length) (passBits C k n qs.length)
      (domainCalls (frameSize n qs.length d k)) (paidDomain C cert k qs D) := by
  apply (domain_within C cert qs D h).combine; rw [domain_erase]; exact (domain_fits C cert qs D h).erase

end ZhukCSP.PolyMeter
