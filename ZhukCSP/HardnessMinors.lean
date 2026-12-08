import ZhukCSP.TaylorAbsorption

namespace ZhukCSP

/-- Arity labels may be finite types other than initial segments. This lets
disjoint blocks of inputs be indexed directly by a product. -/
structure IdemClone (A : Type) where
  mem (X : Type) : ((X → A) → A) → Prop
  proj {X : Type} (i : X) : mem X (fun x => x i)
  comp {X Y : Type} {f : (X → A) → A} {g : X → (Y → A) → A} :
    mem X f → (∀ i, mem Y (g i)) → mem Y (fun x => f (fun i => g i x))
  idem {X : Type} {f : (X → A) → A} : mem X f → ∀ a, f (fun _ => a) = a

namespace IdemClone

variable (C : IdemClone A)

def Minor (f : (X → A) → A) (g : (Y → A) → A) := ∃ σ : X → Y, ∀ x, f (x ∘ σ) = g x

theorem minor_mem {f : (X → A) → A} {g : (Y → A) → A} (hf : C.mem X f) (h : Minor f g) :
    C.mem Y g := by
  obtain ⟨σ,e⟩ := h
  exact (funext e) ▸ C.comp hf (fun i => C.proj (σ i))

/-- An iterated composition on disjoint blocks has every member of a finite
family as a minor. Idempotence collapses all unwanted levels. -/
theorem common_majorant [Fintype L] (Y : L → Type) [∀ l, Fintype (Y l)]
    (g : (l : L) → (Y l → A) → A) (hg : ∀ l, C.mem (Y l) (g l)) :
    ∃ (X : Type) (_ : Fintype X) (f : (X → A) → A), C.mem X f ∧ ∀ l, Minor f (g l) := by
  classical
  have partialFamily (J : Finset L) : ∃ (X : Type) (_ : Fintype X) (f : (X → A) → A),
      C.mem X f ∧ ∀ l ∈ J, Minor f (g l) := by
    induction J using Finset.induction_on with
    | empty => exact ⟨Unit,inferInstance,_,C.proj (),by simp⟩
    | insert l J _ ih =>
      obtain ⟨X,_,f,hf,h⟩ := ih
      let u (x : X × Y l → A) := f (fun i => g l (fun j => x (i,j)))
      have hu : C.mem _ u := C.comp hf (fun i => C.comp (hg l) (fun j => C.proj (i,j)))
      refine ⟨_,inferInstance,u,hu,fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ⟨Prod.snd,fun x => C.idem hf (g _ x)⟩
      · obtain ⟨σ,e⟩ := h k hk
        exact ⟨σ ∘ Prod.fst,fun x => (congrArg f (funext (fun i => C.idem (hg l) (x (σ i))))).trans (e x)⟩
  obtain ⟨X,_,f,hf,h⟩ := partialFamily Finset.univ
  exact ⟨X,inferInstance,f,hf,fun l => h l (Finset.mem_univ _)⟩

/-- If every coordinate is identified across a binary identity, the operation
is Taylor. Two dummy coordinates make the argument cover arities zero and one. -/
theorem separating_coordinate [Fintype X] (none : ∀ n (f : Op A n), C.mem _ f → ¬ IsTaylor f)
    {g : (X → A) → A} (hg : C.mem _ g) :
    ∃ i : X, ∀ l r : X → Fin 2, (∀ x : Fin 2 → A, g (x ∘ l) = g (x ∘ r)) → l i = r i := by
  classical
  by_contra! fail
  let Y := X ⊕ Fin 2
  let e := Fintype.equivFin Y
  let f (x : Fin (Fintype.card Y) → A) := g (fun i => x (e (.inl i)))
  have hf : C.mem _ f := C.comp hg (fun i => C.proj (e (.inl i)))
  apply none _ f hf
  refine ⟨by simp [Y,Fintype.card_sum],C.idem hf,fun i => ?_⟩
  obtain ⟨v,rfl⟩ := e.surjective i
  cases v with
  | inr j =>
    let l : Y → Fin 2 := fun _ => 0
    let r : Y → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
    exact ⟨l ∘ e.symm,r ∘ e.symm,by simp [l],by simp [r],fun x => by simp [f,l,r,Function.comp_def]⟩
  | inl j =>
    obtain ⟨u,v,h,ne⟩ := fail j
    have orient : ∃ l r : X → Fin 2, l j = 0 ∧ r j = 1 ∧
        ∀ x : Fin 2 → A, g (x ∘ l) = g (x ∘ r) := by
      by_cases z : u j = 0
      · exact ⟨u,v,z,by omega,h⟩
      · exact ⟨v,u,by omega,by omega,fun x => (h x).symm⟩
    obtain ⟨l,r,hl,hr,h⟩ := orient
    let lift (a : X → Fin 2) := Sum.elim a (fun _ : Fin 2 => 0) ∘ e.symm
    exact ⟨lift l,lift r,by simp [lift,hl],by simp [lift,hr],fun x => by
      simpa [f,lift,Function.comp_def] using h x⟩

end IdemClone
end ZhukCSP
