import ZhukCSP.PrimDomainLevel

namespace ZhukCSP.Stored
open Search PolyPreprocess

/-- The bound is uniform over all physical encodings passed to a child.
The guarded entry checks its two template bounds before accessing a table. -/
def ChildBound (child : Frame n d → Prim Bool) (f : Nat → Nat → Nat) : Prop :=
  ∀ q, (child q).2 ≤ f n q.rowCount

/-- A residual stage may change its children's row counts. A bound for its
entire execution includes those children at their actual input dimensions. -/
def ResidualPolynomial (linear : ∀ {n}, Residual n d) (k r : Nat) : Prop :=
  ∀ f, PolyBound f → ∃ g, PolyBound g ∧ ∀ {n} (child : Frame n d → Prim Bool),
    ChildBound child f → ∀ q, Bounded q.rows k r → (linear child q).2 ≤ g n q.rowCount

def levelBaseBound (n d : Nat) := 1+(3+(1+n*(2+d*8+5))+0)

def levelStepBound (n m d k r child linear : Nat) :=
  2+(3+(1+n*(2+d*8+5))+((2+m*(6+r*4+6))+1+
    (2+(1+(n*d+1)*(roundBound n m d k r child+linear+7)))))

private theorem levelStep_polynomial (d k r) {f g : Nat → Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n m => levelStepBound n m d k r (f n m) (g n m)) := by
  have inner := bound_add (bound_add (fixed_round_polynomial d k r hf) hg) (bound_const 7)
  have loop := bound_add (bound_const 1)
    (bound_mul (bound_add (bound_mul bound_vars (bound_const d)) (bound_const 1)) inner)
  unfold levelStepBound
  apply bound_add (bound_const 2)
  apply bound_add
  · exact bound_add (bound_const 3) (bound_add (bound_const 1) (bound_mul bound_vars (bound_const _)))
  · exact bound_add (bound_add (bound_add (bound_const 2) (bound_mul bound_rows (bound_const _))) (bound_const 1))
      (bound_add (bound_const 2) loop)

theorem solveFrame_cost (C : PolyPreprocess.Catalog d) (linear : Residual n d)
    (child : Frame n d → Prim Bool) (hc : ChildBound child f)
    (q : Frame n d) (hl : ∀ D, Bounded q.rows k r → (linear child {q with dom := D}).2 ≤ L) :
    2+(solveFrame (DomainTables.prepare C k r) linear child q).2 ≤
      levelStepBound n q.rowCount d k r (f n q.rowCount) L := by
  unfold levelStepBound
  apply Nat.add_le_add_left
  apply emptyOr_cost
  apply withShape_cost
  intro b
  let P := DomainTables.prepare C k r
  let round := frameRound P child q b
  let tail := fun D => linear child {q with dom := D}
  have cr (D) : (round D).2 ≤ roundBound n q.rowCount d k r (f n q.rowCount) :=
    nonlinearRound_cost C q.rows D b _ _ (fun Q X => hc ⟨q.rowCount,Q,X⟩)
  have walk := domainLoop_cost round tail cr (fun D => hl D b) (n*d+1) q.dom
  change 1+(1+(domainLoop round tail (n*d+1) q.dom).steps) ≤ _
  omega

theorem runLevel_polynomial (C : PolyPreprocess.Catalog d) (linear : ∀ {n}, Residual n d)
    (hl : ResidualPolynomial @linear k r) (height : Nat) :
    ∃ f, PolyBound f ∧ ∀ {n}, ChildBound (runLevel (DomainTables.prepare C k r) (linear (n := n)) height) f := by
  induction height with
  | zero =>
    refine ⟨fun n _ => levelBaseBound n d, ?_, fun q => ?_⟩
    · unfold levelBaseBound
      repeat' first | exact bound_const _ | exact bound_vars | apply bound_add | apply bound_mul
    · exact Nat.add_le_add_left (emptyOr_cost q.rows q.dom (fun _ => Prim.ret false) (Nat.le_refl 0)) 1
  | succ j ih =>
    obtain ⟨f,hf,children⟩ := ih
    let charged := fun n m => 1+f n m
    have hcharged : PolyBound charged := bound_add (bound_const 1) hf
    obtain ⟨g,hg,res⟩ := hl charged hcharged
    refine ⟨fun n m => levelStepBound n m d k r (charged n m) (g n m),levelStep_polynomial d k r hcharged hg,?_⟩
    intro n q
    let P := DomainTables.prepare C k r
    let child (s : Frame n d) := Prim.call fun _ => runLevel P linear j s
    have ch : ChildBound child charged := fun s => Nat.add_le_add_left (children s) 1
    have step := solveFrame_cost (L := g n q.rowCount) C linear child ch q (fun D b => res child ch {q with dom := D} b)
    exact ((Nat.add_assoc 1 1 (solveFrame P linear child q).steps).symm.le).trans step

end ZhukCSP.Stored
