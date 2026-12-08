import ZhukCSP.ThreeCopy
import ZhukCSP.SumAbsorption
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace ZhukCSP

/-- One sum label for a system of affine pins. Its image may shrink after
restricting the witness algebra. -/
def SumFiber (w : Op A k) (U : Set A) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G), Idempotent (sumOp (K := G) k) ∧
    ∃ (f : A → G) (c : G), AlgHom (singleAlg w) (singleAlg (sumOp k)) f ∧ ∀ x, x ∈ U ↔ f x = c

theorem SumFiber.preimage {w : Op A k} {v : Op B k} {U : Set A} (h : SumFiber w U)
    {g : B → A} (hom : AlgHom (singleAlg v) (singleAlg w) g) : SumFiber v (g ⁻¹' U) := by
  obtain ⟨G,_,hi,f,c,hf,e⟩ := h
  exact ⟨G,inferInstance,hi,f ∘ g,c,fun s x => (congrArg f (hom s x)).trans (hf s _),fun x => e _⟩

theorem SumFiber.inter_family {I : Type} {w : Op A k} {C : I → Set A} (h : ∀ i, SumFiber w (C i)) :
    SumFiber w {x | ∀ i, x ∈ C i} := by
  classical
  choose G grp hi f c hf eqn using h
  let (i : I) : AddCommGroup (G i) := grp i
  refine ⟨(i : I) → G i,inferInstance,fun a => funext (fun i => ?_),fun x i => f i x,c,?_,?_⟩
  · simpa [sumOp,Finset.sum_apply] using hi i (a i)
  · intro s x; funext i
    simpa [singleAlg,sumOp,Finset.sum_apply,Function.comp_def] using hf i s x
  · intro x; exact ⟨fun hx => funext (fun i => (eqn i x).mp (hx i)),fun e i => (eqn i x).mpr (congrFun e i)⟩

theorem sum_label_heap [AddCommGroup G] {w : Op A (m+2)} (hi : Idempotent (sumOp (K := G) (m+2)))
    {f : A → G} (hom : AlgHom (singleAlg w) (singleAlg (sumOp (m+2))) f) (a b c : A) :
    f (heapMinor w a b c) = f a - f b + f c := by
  have e : f ∘ Fin.cons a (Fin.cons c (fun _ : Fin m => b)) =
      Fin.cons (f a) (Fin.cons (f c) (fun _ => f b)) := by
    funext i; refine Fin.cases rfl (fun j => ?_) i; exact Fin.cases rfl (fun _ => rfl) j
  exact (hom () _).trans ((congrArg (sumOp (m+2)) e).trans (sum_heap_minor m hi ..))

/-- With an origin in the required fiber, the translated range of a label
is an additive subgroup. The restricted algebra maps onto this finite group. -/
theorem normalize_sum_label [Finite A] [AddCommGroup G] {w : Op A (m+2)} {d : Nat}
    (hi : Idempotent (sumOp (K := G) (m+2))) (kill : ∀ y : G, d • y = 0)
    {f : A → G} (hf : AlgHom (singleAlg w) (singleAlg (sumOp (m+2))) f) (a : A) :
    ∃ (H : Type) (_ : Fintype H) (_ : AddCommGroup H), Idempotent (sumOp (K := H) (m+2)) ∧
      (∀ z : H, d • z = 0) ∧ ∃ g : A → H, Function.Surjective g ∧
        AlgHom (singleAlg w) (singleAlg (sumOp (m+2))) g ∧ ∀ x, g x = 0 ↔ f x = f a := by
  classical
  have heap : HeapClosed (Set.range f) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _ ⟨z,rfl⟩
    exact ⟨_,sum_label_heap hi hf x y z⟩
  let H := heapDirection heap (Set.mem_range_self a)
  let g (x : A) : H := ⟨f x - f a,(heap_coset_iff heap (Set.mem_range_self a) _).mp ⟨x,rfl⟩⟩
  have onto : Function.Surjective g := by
    rintro ⟨z,hz⟩
    obtain ⟨x,hx⟩ := (show z + f a ∈ Set.range f from hz)
    exact ⟨x,Subtype.ext (sub_eq_iff_eq_add.mpr hx)⟩
  let : Finite H := Finite.of_surjective _ onto
  refine ⟨H,Fintype.ofFinite H,inferInstance,?_,fun z => Subtype.ext (kill z.val),g,onto,?_,?_⟩
  · intro z; apply Subtype.ext
    simpa [sumOp] using hi z.val
  · intro s x; apply Subtype.ext
    change f (w x) - f a = ↑(∑ i, g (x i))
    rw [show f (w x) = sumOp (m+2) (f ∘ x) from hf s x]
    rw [show (↑(∑ i, g (x i)) : G) = ∑ i, (g (x i)).val from map_sum H.subtype _ _]
    simp only [g,Finset.sum_sub_distrib]
    change _ = _ - sumOp (m+2) (fun _ => f a)
    rw [hi]; rfl
  · intro x
    exact Subtype.ext_iff.trans sub_eq_zero

theorem SumFiber.onto_presentation [Finite A] {w : Op A (m+2)} {U : Set A}
    (h : SumFiber w U) (ne : U.Nonempty) :
    ∃ (H : Type) (_ : Fintype H) (_ : AddCommGroup H), Idempotent (sumOp (K := H) (m+2)) ∧
      ∃ g : A → H, Function.Surjective g ∧ AlgHom (singleAlg w) (singleAlg (sumOp (m+2))) g ∧
        ∀ x, x ∈ U ↔ g x = 0 := by
  obtain ⟨_,_,hi,f,c,hf,eqn⟩ := h
  obtain ⟨a,ha⟩ := ne
  obtain ⟨H,_,_,hH,_,g,onto,hom,ker⟩ := normalize_sum_label hi (d := 0) (fun _ => zero_smul ..) hf a
  exact ⟨H,inferInstance,inferInstance,hH,g,onto,hom,fun x => (eqn x).trans (((eqn a).mp ha) ▸ (ker x).symm)⟩

end ZhukCSP
