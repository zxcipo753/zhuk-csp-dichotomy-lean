import ZhukCSP.LinearSharedRows
import ZhukCSP.PrimeFibers

namespace ZhukCSP.LinearShared

variable {V : Type} {A : V → Type} {w : ∀ v, Op (A v) n} {R : Set ((v : V) → A v)}
    {C : (v : V) → Set (A v)} {u : V} {O : Set V}

/-- Change one input of an absorption term from an unrestricted witness
to another with the same exposed tail. All its other inputs come from
reduced rows. The two outputs are reduced and still have the same tail. -/
theorem absorption_shared_edge (cl : IsSubuniverse (singleAlg (piOp w)) R)
    (t : Term (oneOpSig n) (Fin k)) (ab : AbsorbsWith (singleAlg (piOp w)) t {s | ∀ v, s v ∈ C v} Set.univ)
    {s b x y : (v : V) → A v} (hs : s ∈ R) (sc : ∀ v, s v ∈ C v)
    (hb : b ∈ R) (bc : ∀ v, b v ∈ C v) (hx : x ∈ R) (hy : y ∈ R)
    (xa : x u = s u) (yb : y u = b u) (tails : ∀ i : O, x i.val = y i.val)
    (F : Finset (Fin k)) (j : Fin k) (fresh : j ∉ F) :
    let value (G : Finset (Fin k)) := t.eval (singleAlg (w u)) (fun i => if i ∈ G then b u else s u)
    Shared (projection {z ∈ R | ∀ v, z v ∈ C v} u O) (value F) (value (insert j F)) := by
  classical
  let input (p : (v : V) → A v) (i : Fin k) := if i = j then p else if i ∈ F then b else s
  let output (p : (v : V) → A v) := t.eval (singleAlg (piOp w)) (input p)
  have fits (p) (hp : p ∈ R) : output p ∈ {z ∈ R | ∀ v, z v ∈ C v} := by
    refine ⟨term_closed cl t _ (fun i => ?_),ab _ j (fun _ => trivial) (fun i ne => ?_)⟩
    · by_cases eqn : i = j <;> by_cases mem : i ∈ F <;> simp [input,eqn,mem,hp,hs,hb]
    · by_cases mem : i ∈ F
      · exact (show input p i = b by simp [input,ne,mem]).symm ▸ bc
      · exact (show input p i = s by simp [input,ne,mem]).symm ▸ sc
  have ev (v : V) (p) : output p v = t.eval (singleAlg (w v)) (fun i => input p i v) :=
    hom_term (f := fun z => z v) (M := singleAlg (piOp w)) (fun _ _ => rfl) t _
  have left : output x u = t.eval (singleAlg (w u)) (fun i => if i ∈ F then b u else s u) := by
    rw [ev]; apply congrArg (t.eval _); funext i
    by_cases e : i = j
    · subst i; simp [input,fresh,xa]
    · by_cases mem : i ∈ F <;> simp [input,e,mem]
  have right : output y u = t.eval (singleAlg (w u)) (fun i => if i ∈ insert j F then b u else s u) := by
    rw [ev]; apply congrArg (t.eval _); funext i
    by_cases e : i = j
    · subst i; simp [input,yb]
    · by_cases mem : i ∈ F <;> simp [input,e,mem]
  refine ⟨fun v => output y v.val,⟨output x,fits x hx,left,?_⟩,output y,fits y hy,right,fun _ => rfl⟩
  intro v
  change output x v.val = output y v.val
  rw [ev v.val x,ev v.val y]
  apply congrArg (t.eval _)
  funext i; by_cases e : i = j <;> simp [input,e,tails v]

end ZhukCSP.LinearShared
