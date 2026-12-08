import ZhukCSP.PolyParameterBuffer
import ZhukCSP.PolyGaussianMaps
import ZhukCSP.PolyLinkedRefinement

namespace ZhukCSP.PolyLaws.Parameters

open PolyGaussian Gaussian PolyMixed

variable {w : Op (Fin d) m} {D : Search.State n d}

def totalDim (P : PolyLaws.Parameters w D) := ∑ i, P.dim i

/-- One recovery row is placed in the appropriate prime block. Other
characteristics receive no equations. -/
def cutRows {p dim : Fin k → Nat} (r : Learned p dim) (i : Fin k) : List (Row (ZMod (p i)) (dim i)) :=
  if e : r.1 = i then [e ▸ r.2] else []

theorem cutRows_spec {p dim : Fin k → Nat} [∀ i, Fact (p i).Prime] (r : Learned p dim) (x : Space p dim) :
    (∀ i, Satisfies (cutRows r i) (x i)) ↔ Accepts r x := by
  obtain ⟨i,r⟩ := r
  constructor
  · intro h; simpa [cutRows,Satisfies,Accepts] using h i
  · intro h j; by_cases e : i = j
    · subst j; simpa [cutRows,Satisfies,Accepts] using h
    · simp [cutRows,e,Satisfies]

def substitute (P : PolyLaws.Parameters w D) (F : ∀ i, Family (ZMod (P.p i)) (P.dim i))
    (hom : ∀ i (x : Fin m → Tuple (ZMod (P.p i)) (F i).dim), (F i).eval (∑ j, x j) = ∑ j, (F i).eval (x j)) :
    PolyLaws.Parameters w D where
  closed := P.closed
  chart := P.chart
  minimal := P.minimal
  blocks := P.blocks
  p := P.p
  prime := P.prime
  distinct := P.distinct
  dim i := (F i).dim
  eval x := P.eval (buffered (fun i => (F i).eval (x i)))
  hom x v i := by
    let _ (b : Fin P.blocks) : Fact (P.p b).Prime := ⟨P.prime b⟩
    simp only [buffered_eq]
    rw [← P.hom (fun j b => (F b).eval (x j b))]
    apply congrArg (fun z => P.eval z v i); funext b a
    have point : (fun k => ∑ r, x r b k) = ∑ j, x j b := funext (fun k => (Finset.sum_apply ..).symm)
    apply (congrArg (fun z => (F b).eval z a) point).trans
    exact (congrFun (hom b (fun j => x j b)) a).trans (Finset.sum_apply ..)

def slice (P : PolyLaws.Parameters w D) (idp : ∀ i, Idempotent (sumOp (K := ZMod (P.p i)) m))
    (r : Learned P.p P.dim) : Option (PolyLaws.Parameters w D) :=
  let _ : ∀ i, Fact (P.p i).Prime := fun i => ⟨P.prime i⟩
  let ans := blockBuffer (fun i => parametrize (P.dim i) (cutRows r i))
  if live : ∀ i, (ans i).isSome then
    let F i := (ans i).get (live i)
    have mem i : F i ∈ ans i := (Option.some_get (live i)).symm
    some (P.substitute F (fun i => eval_sum (idp i) (by simpa only [ans,blockBuffer_eq] using mem i)))
  else none

theorem slice_spec (P : PolyLaws.Parameters w D) (idp : ∀ i, Idempotent (sumOp (K := ZMod (P.p i)) m))
    (qs : Search.Input n d) (r : Learned P.p P.dim) :
    let _ : ∀ i, Fact (P.p i).Prime := fun i => ⟨P.prime i⟩
    match P.slice idp r with
    | none => ∀ x, ¬ Accepts r x
    | some Q => ((∃ y, Q.Lifts qs y) ↔ ∃ x, P.Lifts qs x ∧ Accepts r x) ∧
        ((∃ t, ¬ Accepts r t) → Q.totalDim < P.totalDim) := by
  let _ : ∀ i, Fact (P.p i).Prime := fun i => ⟨P.prime i⟩
  let ans i := parametrize (P.dim i) (cutRows r i)
  dsimp only
  by_cases live : ∀ i, (ans i).isSome
  · let F i := (ans i).get (live i)
    have mem i : F i ∈ ans i := (Option.some_get (live i)).symm
    have eqn : P.slice idp r = some (P.substitute F (fun i => eval_sum (idp i) (mem i))) :=
      by simp only [slice,blockBuffer_eq]; exact dite_eq_left live
    rw [eqn]; constructor
    · constructor
      · rintro ⟨y,hy⟩; refine ⟨fun i => (F i).eval (y i),by simpa only [substitute,PolyLaws.Parameters.Lifts,buffered_eq] using hy,(cutRows_spec ..).mp (fun i => ?_)⟩
        exact (range_spec ..).mp ⟨_,mem i,_,rfl⟩
      · rintro ⟨x,hx,sat⟩
        have blocks i := (range_spec ..).mpr ((cutRows_spec ..).mpr sat i)
        have cover i : ∃ y, (F i).eval y = x i := by
          obtain ⟨G,hG,y,hy⟩ := blocks i
          have same := Option.some.inj ((mem i).symm.trans hG)
          subst G; exact ⟨y,hy⟩
        choose y hy using cover; exact ⟨y,by change P.Lifts qs (buffered (fun i => (F i).eval (y i))); rwa [buffered_eq,funext hy]⟩
    · rintro ⟨t,miss⟩
      change (∑ i, (F i).dim) < ∑ i, P.dim i
      apply Finset.sum_lt_sum (fun i _ => dim_le (mem i))
      by_contra! no
      apply miss; apply (cutRows_spec ..).mp; intro i
      have width := (dim_le (mem i)).antisymm (no i (Finset.mem_univ i))
      obtain ⟨u,hu⟩ := full_dim_onto (mem i) width (t i)
      exact (range_spec ..).mp ⟨_,mem i,u,hu⟩
  · have eqn : P.slice idp r = none := by simp only [slice,blockBuffer_eq]; exact dite_eq_right live
    rw [eqn]; intro x yes
    apply live; intro i
    obtain ⟨F,hF,_⟩ := (range_spec ..).mpr ((cutRows_spec ..).mpr yes i)
    exact Option.isSome_iff_exists.mpr ⟨_,hF⟩

end ZhukCSP.PolyLaws.Parameters
