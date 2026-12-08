import ZhukCSP.LabelledRestriction

namespace ZhukCSP

/-- The pp relation obtained by putting three independent copies of the
old relation at the occupied corners of a rectangle (9.8–9.9). -/
def ThreeCopy (R : A → B → Prop) (a : A) (b : B) :=
  ∃ c d, R a d ∧ R c d ∧ R c b

theorem threeCopy_contains {R : A → B → Prop} {a b} (h : R a b) : ThreeCopy R a b :=
  ⟨a,b,h,h,h⟩

theorem threeCopy_compatible {M : Alg S A} {N : Alg S B} {R : A → B → Prop}
    (cl : Compatible M N R) : Compatible M N (ThreeCopy R) := by
  intro s x y h; choose c d hx hc hy using h
  exact ⟨M.op s c,N.op s d,cl s x d hx,cl s c d hc,cl s c y hy⟩

theorem threeCopy_strict_iff {R : A → B → Prop} :
    (∃ a b, ThreeCopy R a b ∧ ¬ R a b) ↔ ¬ RectangularAt R := by
  classical
  constructor
  · rintro ⟨a,b,⟨c,d,h,k,l⟩,miss⟩ rect; exact miss (rect h k l)
  · intro h
    by_contra! none
    exact h (fun x y z => none _ _ ⟨_,_,x,y,z⟩)

/-- A crucial missing tuple extends to three old rows whenever the cut
violates the parallelogram property. -/
theorem critical_threeCopy {M : Alg S A} {N : Alg S B} {R : A → B → Prop}
    (cl : Compatible M N R) (crit : CriticalTuple M N R) (fails : ¬ RectangularAt R) :
    ∃ a b, ¬ R a b ∧ ThreeCopy R a b := by
  obtain ⟨a,b,miss,all⟩ := crit
  exact ⟨a,b,miss,all _ (threeCopy_compatible cl) (fun _ _ => threeCopy_contains)
    (threeCopy_strict_iff.mpr fails)⟩

/-- Intersection of the kernels of all prime-sum quotient maps. Each
quotient is surjective, so constant maps to larger carriers play no role. -/
def primeKernel (w : Op A k) : Congruence (singleAlg w) where
  r a b := ∀ (p : Nat) [Fact p.Prime] (f : A → ZMod p), Function.Surjective f →
    AlgHom (singleAlg w) (singleAlg (sumOp k)) f → f a = f b
  iseqv := {
    refl := fun _ _ _ _ _ _ => rfl
    symm := fun h p _ f onto hom => (h p f onto hom).symm
    trans := fun h g p _ f onto hom => (h p f onto hom).trans (g p f onto hom) }
  compat := by
    intro s x y h p _ f onto hom
    exact (hom s x).trans ((congrArg (sumOp k) (funext (fun i => h i p f onto hom))).trans (hom s y).symm)

def heapMinor (w : Op A (m+2)) (a b c : A) := w (Fin.cons a (Fin.cons c (fun _ => b)))

theorem map_heapMinor [AddCommGroup G] {w : Op A (m+2)} (hw : Idempotent w)
    {f : A → G} (onto : Function.Surjective f) (hom : AlgHom (singleAlg w) (singleAlg (sumOp (m+2))) f)
    (a b c : A) : f (heapMinor w a b c) = f a - f b + f c := by
  have hi : Idempotent (sumOp (K := G) (m+2)) := by
    intro z; obtain ⟨d,rfl⟩ := onto z
    exact (hom () (fun _ => d)).symm.trans (congrArg f (hw d))
  have h : f ∘ Fin.cons a (Fin.cons c (fun _ : Fin m => b)) =
      Fin.cons (f a) (Fin.cons (f c) (fun _ => f b)) := by
    funext i; refine Fin.cases rfl (fun j => ?_) i; exact Fin.cases rfl (fun _ => rfl) j
  exact (hom () _).trans ((congrArg (sumOp (m+2)) h).trans (sum_heap_minor m hi ..))

/-- One old row simultaneously lifts the missing corner modulo *every*
prime-sum factor. The two sides of the cut can each represent a block of
coordinates. This is the affine completion before further strategy descent. -/
theorem threeCopy_lifts_linear {u : Op A (m+2)} {v : Op B (m+2)}
    (hu : Idempotent u) (hv : Idempotent v) {R : A → B → Prop}
    (cl : Compatible (singleAlg u) (singleAlg v) R) {a b} (h : ThreeCopy R a b) :
    ∃ x y, R x y ∧ (primeKernel u).r x a ∧ (primeKernel v).r y b := by
  obtain ⟨c,d,h1,h2,h3⟩ := h
  refine ⟨heapMinor u a c c,heapMinor v d d b,cl () _ _
    (Fin.forall_fin_succ.mpr ⟨h1,Fin.forall_fin_succ.mpr ⟨h3,fun _ => h2⟩⟩),?_,?_⟩
  · intro p _ f onto hom; simp [map_heapMinor hu onto hom]
  · intro p _ f onto hom; simp [map_heapMinor hv onto hom]

end ZhukCSP
