import ZhukCSP.PrimDomainBudget
import ZhukCSP.PrimSearch

namespace ZhukCSP.Stored
open Search PolySolve PolyPreprocess PolyIrreducibility

variable {S : Signature} {symbols : Fin t ≃ S.Sym}

theorem Decoder.decode_table (B : Book symbols d) {T : Template S (Fin d)} (ok : B.Exact T)
    (dec : ∀ i, DecidablePred (T.rel i)) (row : PolyExplicit.Row symbols n) :
    ((Decoder.ofBook B).decode row).1.table = atomTable T dec row.atom := by
  cases row with
  | rel i scope =>
    change (storedConstraint scope (B.fetch i).1).1.table = _
    rw [storedConstraint_value]
    apply congrArg (Table.mk _ scope.get)
    ext v
    exact (List.mem_toFinset.trans List.mem_map).trans ((ok i v).trans
      ((@Finset.mem_filter _ (T.rel (symbols i)) (dec _) Finset.univ v).trans
        (and_iff_right (Finset.mem_univ _))).symm)
  | eq x y =>
    change (storedConstraint ((#v[].push x).push y) (List.ofFn (fun i : Fin d => #v[i,i]))).1.table = _
    rw [storedConstraint_value]
    have sc : ((#v[].push x).push y).get = ![x,y] := by funext j; fin_cases j <;> rfl
    change Table.mk 2 _ _ = Table.mk 2 _ _
    rw [sc]
    apply congrArg (Table.mk 2 ![x,y])
    ext v
    simp only [List.mem_toFinset,List.mem_map,List.mem_ofFn,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩; rfl
    · intro e
      exact ⟨#v[v 0,v 0],⟨v 0,rfl⟩,funext (fun j => by fin_cases j; rfl; exact e)⟩

theorem Decoder.compile_network (B : Book symbols d) {T : Template S (Fin d)} (ok : B.Exact T)
    (dec : ∀ i, DecidablePred (T.rel i)) (xs : Vector (PolyExplicit.Row symbols n) m) :
    network ((Decoder.ofBook B).compile xs).1 = compileInstance T dec (PolyExplicit.instanceOf xs) (List.finRange m) := by
  unfold network compileInstance
  change _ = (List.finRange m).map (fun i => atomTable T dec (xs.get i).atom)
  rw [← List.ofFn_eq_map]
  apply congrArg List.ofFn
  funext i
  rw [Decoder.compile_get]
  exact Decoder.decode_table B ok dec _

theorem fullBoard_set : domainSet (board n d (fun _ => Prim.ret true)).1 = Finset.univ := by
  ext z
  rw [domain_mem,at_board]
  exact ⟨fun _ => Finset.mem_univ _,fun _ => rfl⟩

def Decoder.runDomain (B : Decoder symbols d) (P : DomainTables d k) (linear : ∀ {n}, Residual n d)
    (height : Nat) (xs : Vector (PolyExplicit.Row symbols n) m) : Prim Bool := do
  let rows ← B.compile xs
  let D ← board n d (fun _ => Prim.ret true)
  Prim.call fun _ => runLevel P linear height ⟨m,rows,D⟩

theorem fixed_depth_rank (qs : Input n d) (D : State n d) (arity : PolyWeakening.ArityBound k qs) :
    recursionRank k qs D < PolyMeter.depth d k := by
  have dom : largest D ≤ d := Finset.sup_le fun v _ => by simpa using (fibre D v).card_le_univ
  have rel := PolyWeakening.maximum_le_height arity D
  have bound := Nat.mul_le_mul_right (PolyComplexity.relationHeight d k+1) dom
  unfold recursionRank PolyMeter.depth
  rw [Nat.succ_mul]
  omega

/-- Both decoded rows and strict weakenings fit this fixed tuple capacity. -/
def Decoder.domainTupleLimit (B : Decoder symbols d) : Nat := max B.maxTuples ((d+1)^B.maxArity)

theorem Decoder.runDomain_spec {T : Template S (Fin d)} (B : Book symbols d) (exactB : B.Exact T)
    (C : PolyPreprocess.Catalog d) (cert : C.Valid T) (linear : ∀ {n}, Residual n d)
    (finish : ∀ {n}, ModelResidual n d)
    (agreement : ∀ n, ResidualAgrees (linear (n := n)) finish (Decoder.ofBook B).maxArity (Decoder.ofBook B).domainTupleLimit)
    (valid : ∀ n, ResidualValid C (finish (n := n)) (Decoder.ofBook B).maxArity)
    (xs : Vector (PolyExplicit.Row symbols n) m) :
    let dec := Decoder.ofBook B
    (dec.runDomain (DomainTables.prepare C dec.maxArity dec.domainTupleLimit) (@linear) (PolyMeter.depth d dec.maxArity) xs).1 = true ↔
      Solvable T (PolyExplicit.instanceOf xs) := by
  classical
  let dec := Decoder.ofBook B
  let qs := (dec.compile xs).1
  let D := (board n d (fun _ => Prim.ret true)).1
  let frame : Frame n d := ⟨m,qs,D⟩
  let k := dec.maxArity
  let height := PolyMeter.depth d k
  let R (i : S.Sym) : DecidablePred (T.rel i) := Classical.decPred _
  have same := Decoder.compile_network B exactB R xs
  have original := dec.compiled_bounded xs
  have cap : Bounded qs k dec.domainTupleLimit := fun i =>
    ⟨(original i).1,(original i).2.trans (le_max_left ..)⟩
  have ar : PolyWeakening.ArityBound k (network qs) := by
    intro q h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact (cap i).1
  have eqn := runLevel_agrees C linear finish (agreement n) height frame cap
  change (runLevel _ linear height frame).1 = true ↔ _
  rw [eqn]
  have full : domainSet D = Finset.univ := fullBoard_set
  have closed : ClosedInput C.apply (network qs) := by
    rw [show network qs = _ from same]
    exact compile_closed T R _ _ cert.poly
  have dom : DomainsClosed (fun _ => C.apply) (domainSet D) := by
    rw [full]
    exact fun _ _ _ => Finset.mem_univ _
  have correct := modelLevel_correct C cert finish (valid n) height (network qs) (domainSet D)
    ar closed dom (Or.inr (fixed_depth_rank _ _ ar))
  refine correct.trans ?_
  rw [full,show network qs = _ from same]
  exact compiled_iff T R _ _ List.mem_finRange

theorem Decoder.runDomain_polynomial (B : Decoder symbols d) (C : PolyPreprocess.Catalog d)
    (linear : ∀ {n}, Residual n d) (hl : ResidualPolynomial @linear k r) (height) :
    ∃ c e, ∀ {n m} (xs : Vector (PolyExplicit.Row symbols n) m),
      (B.runDomain (DomainTables.prepare C k r) @linear height xs).2 ≤ c*(n+m+1)^e := by
  obtain ⟨f,hf,level⟩ := runLevel_polynomial C @linear hl height
  have poly : PolyBound (fun n m => 3+m*13+(boardBound n d 0+(1+f n m))) := by
    apply bound_add (bound_add (bound_const 3) (bound_mul bound_rows (bound_const 13)))
    apply bound_add _ (bound_add (bound_const 1) hf)
    unfold boardBound
    exact bound_add (bound_const 2) (bound_mul bound_vars (bound_const _))
  obtain ⟨c,e,bound⟩ := poly
  refine ⟨c,e,fun {n m} xs => ?_⟩
  let q : Frame n d := ⟨m,(B.compile xs).1,(board n d (fun _ => Prim.ret true)).1⟩
  exact (Nat.add_le_add (B.compile_cost xs) (Nat.add_le_add
    (board_cost (fun _ => Prim.ret true) 0 (fun _ => Nat.le_refl 0)) (Nat.add_le_add_left (level q) 1))).trans (bound n m)

def noLinear : Residual n d := fun _ _ => Prim.ret (.inl false)
def noLinearModel : ModelResidual n d := fun _ _ _ => .inl false

theorem noLinear_agrees (n d k r : Nat) : ResidualAgrees (noLinear (n := n) (d := d)) noLinearModel k r :=
  fun _ _ _ _ _ => rfl

theorem noLinear_polynomial (d k r : Nat) : ResidualPolynomial (d := d) (fun {n} => noLinear (n := n) (d := d)) k r := by
  intro _ _
  exact ⟨fun _ _ => 0,bound_const 0,fun _ _ _ _ => Nat.le_refl 0⟩

theorem noLinear_valid {T : Template S (Fin d)} (C : PolyPreprocess.Catalog d) (cert : C.Valid T)
    (nl : NonlinearDomains C.apply) (n k : Nat) : ResidualValid C (noLinearModel (n := n)) k := by
  intro sub lim ok qs D dom cl ar room linear
  obtain ⟨_,_,_,big,none⟩ := linear
  have ex : ∃ v, 1 < (fibre D v).card := by
    by_contra! small
    exact (Nat.not_le_of_gt big) (Finset.sup_le (fun v _ => small v))
  obtain ⟨v,hv⟩ := ex
  obtain ⟨c,hc⟩ := pick_live cert.priority nl dom hv
  rw [none] at hc
  contradiction

end ZhukCSP.Stored
