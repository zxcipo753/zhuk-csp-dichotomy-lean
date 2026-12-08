import ZhukCSP.HardnessMinors
import ZhukCSP.HardnessWNU

namespace ZhukCSP.IdemClone

abbrev Binary (C : IdemClone A) := {g : Op A 2 // C.mem _ g}

def binaryApply (C : IdemClone A) {f : (X → A) → A} (hf : C.mem X f)
    (v : X → C.Binary) : C.Binary := ⟨_,C.comp hf (fun i => (v i).property)⟩

/-- The binary operations form a subalgebra of the power indexed by A².
A single two-colouring of this subalgebra interprets *every* operation as
a projection. The choice of coordinate is independent of its arguments. -/
theorem projection_factor (C : IdemClone A) [Fintype A]
    (none : ∀ n (f : Op A n), C.mem _ f → ¬ IsTaylor f) :
    ∃ q : C.Binary → Fin 2, (∀ i, q ⟨_,C.proj i⟩ = i) ∧
      ∀ n (f : Op A n) (hf : C.mem _ f), ∃ i, ∀ v, q (C.binaryApply hf v) = q (v i) := by
  classical
  let D := C.Binary
  let Color := D → Fin 2
  let normal (q : Color) := ∀ i, q ⟨_,C.proj i⟩ = i
  by_contra h
  have bad (q : Color) : ∃ (n : Nat) (f : Op A n) (hf : C.mem _ f), normal q →
      ¬ ∃ i, ∀ v, q (C.binaryApply hf v) = q (v i) := by
    by_cases good : normal q
    · have neg : ¬ ∀ n (f : Op A n) (hf : C.mem _ f), ∃ i, ∀ v,
          q (C.binaryApply hf v) = q (v i) := fun all => h ⟨q,good,all⟩
      obtain ⟨n,hn⟩ := Classical.not_forall.mp neg
      obtain ⟨f,hf⟩ := Classical.not_forall.mp hn
      obtain ⟨mem,fail⟩ := Classical.not_forall.mp hf
      exact ⟨n,f,mem,fun _ => fail⟩
    · exact ⟨1,_,C.proj 0,fun hn => (good hn).elim⟩
  choose n f hf fails using bad
  obtain ⟨X,_,g,hg,outer⟩ := C.common_majorant (fun q => Fin (n q)) f hf
  obtain ⟨Y,_,u,hu,inner⟩ := C.common_majorant (fun _ : D => Fin 2) Subtype.val Subtype.property
  choose ls repr using inner
  let w (x : X × Y → A) := g (fun i => u (fun j => x (i,j)))
  have hw : C.mem _ w := C.comp hg (fun i => C.comp hu (fun j => C.proj (i,j)))
  obtain ⟨⟨i,j⟩,sep⟩ := C.separating_coordinate none hw
  let q (v : D) := ls v j
  have normalQ : normal q := by
    intro k
    apply sep (fun p => ls ⟨_,C.proj k⟩ p.2) (fun _ => k)
    intro x
    exact (C.idem hg _).trans ((repr ⟨_,C.proj k⟩ x).trans
      ((C.idem hg _).trans (C.idem hu (x k))).symm)
  obtain ⟨σ,law⟩ := outer q
  apply fails q normalQ
  refine ⟨σ i,fun v => ?_⟩
  let d := C.binaryApply (hf q) v
  apply sep (fun p => ls d p.2) (fun p => ls (v (σ p.1)) p.2)
  intro x
  calc
    _ = d.val x := (C.idem hg _).trans (repr d x)
    _ = g (fun k => (v (σ k)).val x) := (law (fun l => (v l).val x)).symm
    _ = _ := congrArg g (funext (fun k => (repr (v (σ k)) x).symm))

def ofAlgebra (M : Alg S A) (idem : M.Idem) : IdemClone A where
  mem X f := ∃ t : Term S X, ∀ x, t.eval M x = f x
  proj i := ⟨.var i,fun _ => rfl⟩
  comp := by
    rintro X Y f g ⟨t,ht⟩ h
    choose u hu using h
    exact ⟨t.subst u,fun x => (Term.eval_subst ..).trans
      ((congrArg (fun a => t.eval M a) (funext (fun i => hu i x))).trans (ht _))⟩
  idem := fun ⟨t,h⟩ a => (h _).symm.trans (term_idem idem t a)

/-- The factor map's kernel is a congruence on binary term functions and its
quotient is isomorphic to the two-element algebra of the indicated projections. -/
theorem algebra_factor_of_no_taylor [Fintype A] {M : Alg S A} (idem : M.Idem)
    (none : ∀ n (t : Term S (Fin n)), ¬ IsTaylor (fun x => t.eval M x)) :
    ∃ (B : Set (Op A 2)) (closed : IsSubuniverse (coordinateAlg M (Tuple A 2)) B)
      (i : (s : S.Sym) → Fin (S.ar s)) (q : B → Fin 2),
      Function.Surjective q ∧ AlgHom (subsetAlg closed) ⟨fun s x => x (i s)⟩ q ∧
      (∃ θ : Congruence (subsetAlg closed), θ.toSetoid = Setoid.ker q ∧
        Nonempty (Quotient θ.toSetoid ≃ Fin 2)) := by
  let C := ofAlgebra M idem
  obtain ⟨q,norm,all⟩ := C.projection_factor (fun n f ⟨t,ht⟩ => (funext ht) ▸ none n t)
  have basic (s : S.Sym) : C.mem _ (M.op s) := ⟨.app s Term.var,fun _ => rfl⟩
  let closed : IsSubuniverse (coordinateAlg M (Tuple A 2)) (C.mem (Fin 2)) :=
    fun s x hx => C.comp (f := M.op s) (g := x) (basic s) hx
  choose i hi using fun s => all _ _ (basic s)
  have onto : Function.Surjective q := fun j => ⟨_,norm j⟩
  let hom : AlgHom (subsetAlg closed) ⟨fun s x => x (i s)⟩ q := fun s x => hi s x
  exact ⟨_,closed,i,q,onto,hom,kernelCongruence hom,rfl,⟨kernelEquiv hom onto⟩⟩

/-- Induction on a term follows its chosen input at each operation symbol.
Consequently it preserves every relation, of every finite arity. -/
theorem projection_terms_preserve (pick : (s : S.Sym) → Fin (S.ar s))
    (t : Term S (Fin m)) (R : Rel A k) :
    Preserves (fun x => t.eval (⟨fun s v => v (pick s)⟩ : Alg S A) x) R := by
  induction t with
  | var i => exact preserves_proj i R
  | app s _ ih => exact ih (pick s)

end ZhukCSP.IdemClone
