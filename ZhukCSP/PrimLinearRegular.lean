import ZhukCSP.PrimWeakFrames

namespace ZhukCSP.Stored
open Search PolySolve PolyPreprocess PolyIrreducibility
open PolyWeakening (pinAt checkEvery every)

/-- Materialize the entire weakened network once and reuse it for each unary pin. -/
def relaxedPins (W : WeakeningBook d k) (child : Frame n d → Prim Bool) (q : Frame n d)
    (b : ∀ i, (q.rows.get i).arity ≤ k) :=
  Prim.seq (weakVector W q.rows q.dom b) fun rows => board n d fun z =>
    Prim.both (atCell q.dom z) fun _ => Prim.seq (pinValue q.dom z) fun D =>
      Prim.call fun _ => child ⟨rows.count,rows.data,D⟩

theorem relaxedPins_spec (w : Op (Fin d) a) (q : Frame n d) (b : Bounded q.rows k r)
    (rOk : (d+1)^k ≤ r) (agree : Agrees child sub k r) :
    domainSet (relaxedPins (prepareWeakening w k) child q (fun i => (b i).1)).1 =
      checkEvery sub w (network q.rows) (domainSet q.dom) := by
  let rows := (weakVector (prepareWeakening w k) q.rows q.dom (fun i => (b i).1)).1
  have small := weakVector_bounded w q.rows q.dom (fun i => (b i).1)
  have cap : Bounded rows.data k r := fun i => ⟨(small i).1,(small i).2.trans rOk⟩
  let call (z : Point n d) := Prim.both (atCell q.dom z) fun _ =>
    Prim.seq (pinValue q.dom z) fun D => Prim.call fun _ => child ⟨rows.count,rows.data,D⟩
  change domainSet (board n d call).1 = _
  ext z
  rw [domain_mem,at_board,checkEvery,Finset.mem_filter,domain_mem]
  unfold call
  rw [Prim.both_spec]
  apply and_congr_right
  intro _
  change (child ⟨rows.count,rows.data,(pinValue q.dom z).1⟩).1 = true ↔ _
  have val := agree ⟨rows.count,rows.data,(pinValue q.dom z).1⟩ cap
  change (child ⟨rows.count,rows.data,(pinValue q.dom z).1⟩).1 =
    sub (network rows.data) (domainSet (pinValue q.dom z).1) at val
  rw [val,pinValue_spec,show network rows.data = _ from weakVector_network w q.rows q.dom _]

def relaxedBound (n m d k r b : Nat) :=
  weakVectorBound m d k r+boardBound n d (3+(boardBound n d 6+(1+b)))

theorem relaxedPins_cost (w : Op (Fin d) a) (q : Frame n d) (b : Bounded q.rows k r)
    (B : Nat) (children : ∀ s : Frame n d, s.rowCount ≤ q.rowCount*PolyMeter.scopeTables d k → (child s).2 ≤ B) :
    (relaxedPins (prepareWeakening w k) child q (fun i => (b i).1)).2 ≤
      relaxedBound n q.rowCount d k r B := by
  let rows := (weakVector (prepareWeakening w k) q.rows q.dom (fun i => (b i).1)).1
  have count := weakVector_count w q.rows q.dom (fun i => (b i).1)
  apply Nat.add_le_add (weakVector_cost w q.rows q.dom b)
  apply board_cost
  intro z
  apply (Prim.both_cost _ _).trans
  apply Nat.add_le_add_left
  exact Nat.add_le_add (pinValue_cost _ _) (Nat.add_le_add_left (children ⟨rows.count,rows.data,_⟩ count) 1)

def afterRelaxation (W : WeakeningBook d k) (child : Frame n d → Prim Bool) (q : Frame n d)
    (b : ∀ i, (q.rows.get i).arity ≤ k) (next : Residual n d) : Prim (Bool ⊕ Board n d Bool) := do
  let E ← relaxedPins W child q b
  let same ← domainEq E q.dom
  Prim.branch same (fun _ => Prim.call fun _ => next child q) (fun _ => Prim.ret (.inr E))

def regularFirst (W : WeakeningBook d k) (r : Nat) (next : Residual n d) : Residual n d :=
  fun child q => Prim.seqEq (shapeCheck k r q.rows) fun ok eqn => Prim.seq Prim.tag fun _ =>
    if yes : ok = true then
      afterRelaxation W child q (fun i => ((shapeCheck_spec q.rows).mp (eqn ▸ yes) i).1) next
    else Prim.ret (.inl false)

def regularModel (w : Op (Fin d) a) (next : ModelResidual n d) : ModelResidual n d :=
  fun sub qs D =>
    let E := checkEvery sub w qs D
    if E = D then next sub qs D else .inr E

theorem regularFirst_agrees (w : Op (Fin d) a) (rOk : (d+1)^k ≤ r)
    (h : ResidualAgrees (n := n) next finish k r) :
    ResidualAgrees (regularFirst (prepareWeakening w k) r next) (regularModel w finish) k r := by
  intro child sub agree q cap
  change Sum.map id domainSet (Prim.result (α := Bool ⊕ Board n d Bool)
    (if yes : (shapeCheck k r q.rows).1 = true then _ else _)) = _
  rw [dite_eq_left ((shapeCheck_spec q.rows).mpr cap)]
  let E := (relaxedPins (prepareWeakening w k) child q (fun i => (cap i).1)).1
  have spec : domainSet E = _ := relaxedPins_spec w q cap rOk agree
  change Sum.map id domainSet (Prim.branch (domainEq E q.dom).1 _ _).1 = _
  unfold regularModel
  rw [← spec]
  by_cases eqn : domainSet E = domainSet q.dom
  · rw [(domainEq_spec E q.dom).mpr eqn,ite_eq_left eqn]
    exact h child sub agree q cap
  · rw [Bool.eq_false_iff.mpr (fun yes => eqn ((domainEq_spec E q.dom).mp yes)),ite_eq_right eqn]
    rfl

private theorem pinnedDomain_closed {w : Op (Fin d) a} (idem : Idempotent w) {D : State n d}
    (dom : DomainsClosed (fun _ => w) D) (z : Point n d) :
    DomainsClosed (fun _ => w) (pinAt D z) := by
  intro v x hx
  have mem j := Finset.mem_filter.mp (hx j)
  apply Finset.mem_filter.mpr
  refine ⟨dom v x (fun j => (mem j).1),?_⟩
  by_cases eqn : v = z.1
  · right
    exact (congrArg w (funext (fun j => (mem j).2.resolve_left (fun ne => ne eqn)))).trans (idem _)
  · exact Or.inl eqn

theorem regularFirst_valid {T : Template S (Fin d)} (C : PolyPreprocess.Catalog d) (cert : C.Valid T)
    (h : ResidualValid C (n := n) finish k) : ResidualValid C (regularModel C.apply finish) k := by
  intro sub lim ok qs D dom cl ar room linear
  have fallback := h sub lim ok qs D dom cl ar room linear
  have one := linear.1.1
  let E := checkEvery sub C.apply qs D
  have pinned (z : Point n d) (_ : z ∈ D) :
      sub (every C.apply D qs) (pinAt D z) = true ↔ Sat (every C.apply D qs) (pinAt D z) := by
    apply ok _ _ (PolyWeakening.every_arity ar _ _) (PolyWeakening.every_closed qs C.apply D)
      (pinnedDomain_closed cert.special.1.2.1 dom z)
    by_cases empty : every C.apply D qs = []
    · exact Or.inl empty
    · have subE : pinAt D z ⊆ D := Finset.filter_subset ..
      have rel := PolyWeakening.weaker_maximum subE C.apply one ar empty
      exact Or.inr ((Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _
        (Finset.sup_le fun v _ => cap_subset subE (largest_cap D) v)) rel).trans_le room)
  change match (if E = D then finish sub qs D else Sum.inr E) with | .inl b => _ | .inr X => _
  by_cases eqn : E = D
  · rw [ite_eq_left eqn]; exact fallback
  · rw [ite_eq_right eqn]
    exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,eqn⟩,
      PolyWeakening.checkEvery_closed sub qs dom pinned,exists_congr (PolyWeakening.checkEvery_keeps C.apply qs D pinned)⟩

theorem regularFirst_cost (w : Op (Fin d) a) (q : Frame n d) (b : Bounded q.rows k r)
    (child : Frame n d → Prim Bool) (next : Residual n d) (B : Nat)
    (children : ∀ s : Frame n d, s.rowCount ≤ q.rowCount*PolyMeter.scopeTables d k → (child s).2 ≤ B) :
    (regularFirst (prepareWeakening w k) r next child q).2 ≤ 2+q.rowCount*(6+r*4+6)+
      (1+(relaxedBound n q.rowCount d k r B + (eqBound n d+(1+(1+(next child q).2))))) := by
  let W := prepareWeakening w k
  let pins := relaxedPins W child q (fun i => (b i).1)
  have length := shapeCheck_cost (k := k) (r := r) q.rows
  change (shapeCheck k r q.rows).steps+(1+Prim.steps (α := Bool ⊕ Board n d Bool) (if yes : (shapeCheck k r q.rows).1 = true then _ else _)) ≤ _
  rw [dite_eq_left ((shapeCheck_spec q.rows).mpr b)]
  apply Nat.add_le_add length
  apply Nat.add_le_add_left
  apply Nat.add_le_add (relaxedPins_cost w q b B children)
  apply Nat.add_le_add (domainEq_cost pins.1 q.dom)
  change (Prim.branch (domainEq pins.1 q.dom).1 _ _).steps ≤ _
  cases (domainEq pins.1 q.dom).1 with
  | true => rfl
  | false => change 1+0 ≤ 1+(1+_); omega

private theorem polynomial_power {f : Nat → Nat → Nat} (h : PolyBound f) (e : Nat) :
    PolyBound (fun n m => (f n m)^e) := by
  induction e with
  | zero => simpa only [pow_zero] using bound_const 1
  | succ e ih => simpa only [pow_succ] using bound_mul ih h

theorem regularFirst_polynomial (w : Op (Fin d) a) (next : ∀ {n}, Residual n d)
    (law : ResidualPolynomial @next k r) :
    ResidualPolynomial (fun {n} => regularFirst (prepareWeakening w k) r (next (n := n))) k r := by
  intro f hf
  obtain ⟨g,hg,exitCost⟩ := law f hf
  obtain ⟨c,e,h⟩ := hf
  let rate := PolyMeter.scopeTables d k
  let b := fun n m => c*(n+m*rate+1)^e
  have hb : PolyBound b := bound_mul (bound_const c) (polynomial_power
    (bound_add (bound_add bound_vars (bound_mul bound_rows (bound_const rate))) (bound_const 1)) e)
  have weak : PolyBound (fun _ m => weakVectorBound m d k r) := by
    unfold weakVectorBound
    repeat' first | exact bound_const _ | exact bound_rows | apply bound_add | apply bound_mul
  have pins : PolyBound (fun n m => relaxedBound n m d k r (b n m)) := by
    unfold relaxedBound
    apply bound_add weak
    unfold boardBound
    repeat' first | exact bound_const _ | exact bound_vars | exact hb | apply bound_add | apply bound_mul
  refine ⟨fun n m => 2+m*(6+r*4+6)+(1+(relaxedBound n m d k r (b n m)+(eqBound n d+(1+(1+g n m))))),?_,?_⟩
  · apply bound_add (bound_add (bound_const 2) (bound_mul bound_rows (bound_const _)))
    apply bound_add (bound_const 1)
    apply bound_add pins
    apply bound_add _ (bound_add (bound_const 1) (bound_add (bound_const 1) hg))
    unfold eqBound
    exact bound_add (bound_const 1) (bound_mul bound_vars (bound_const _))
  · intro n child childCost q cap
    have allowed (s : Frame n d) (le : s.rowCount ≤ q.rowCount*rate) : (child s).steps ≤ b n q.rowCount :=
      (childCost s).trans ((h n s.rowCount).trans (Nat.mul_le_mul_left c
        (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left le n) 1) e)))
    apply (regularFirst_cost w q cap child next _ allowed).trans
    dsimp only
    repeat apply Nat.add_le_add_left
    exact exitCost child childCost q cap

end ZhukCSP.Stored
