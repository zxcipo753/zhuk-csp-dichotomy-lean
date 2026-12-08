import ZhukCSP.LocalStrongTraces
import ZhukCSP.LinkedQuotients

namespace ZhukCSP.Simplified

open Relation

theorem map_eqv_path {R : A → A → Prop} {S : B → B → Prop} {f : A → B}
    (edge : ∀ a b, R a b → S (f a) (f b)) {a b} (p : EqvGen R a b) : EqvGen S (f a) (f b) := by
  induction p with
  | rel a b e => exact .rel _ _ (edge a b e)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ l r => exact .trans _ _ _ l r

/-- Change the coordinates of a constant tuple one at a time. At most one
argument of the absorbing term traverses the given ambient path. -/
theorem path_inside_absorber {M : Alg S A} (idem : M.Idem) {R : A → A → Prop}
    (cl : Compatible M M R) (diag : ∀ a, R a a) {B : Set A} (abs : Absorbing M B Set.univ)
    (a b : B) (p : EqvGen R a.val b.val) : EqvGen (fun x y : B => R x.val y.val) a b := by
  classical
  obtain ⟨k,_,_,bc,_,t,ht⟩ := abs
  let ts (F : Finset (Fin k)) (j) : A := if j ∈ F then b.val else a.val
  have inside (F) (j) : ts F j ∈ B := by dsimp [ts]; split <;> first | exact a.property | exact b.property
  let eval (F) : B := ⟨t.eval M (ts F),term_closed bc t _ (inside F)⟩
  have walk (F : Finset (Fin k)) : EqvGen (fun x y : B => R x.val y.val) (eval ∅) (eval F) := by
    induction F using Finset.induction_on with
    | empty => exact .refl _
    | insert j F out ih =>
      let args (x : A) (l : Fin k) := if l = j then x else ts F l
      let f (x : A) : B := ⟨t.eval M (args x),ht _ j (fun _ => trivial)
        (fun l ne => by simpa [args,ne] using inside F l)⟩
      have path := map_eqv_path (f := f) (S := fun u v : B => R u.val v.val) (fun c d e =>
        compatible_term cl t (x := args c) (y := args d) (fun l => by
          by_cases h : l = j <;> simp only [args,h,ite_true,ite_false] <;> first | exact e | apply diag)) p
      have lo : f a.val = eval F := by
        apply Subtype.ext; apply congrArg (t.eval M); funext l
        by_cases he : l = j <;> simp [args,ts,he,out]
      have up : f b.val = eval (insert j F) := by
        apply Subtype.ext; apply congrArg (t.eval M); funext l
        by_cases he : l = j <;> simp [args,ts,he]
      exact .trans _ _ _ ih (lo ▸ up ▸ path)
  have start : eval ∅ = a := Subtype.ext (by simpa [eval,ts] using term_idem idem t a.val)
  have finish : eval Finset.univ = b := Subtype.ext (by simpa [eval,ts] using term_idem idem t b.val)
  exact start ▸ finish ▸ walk Finset.univ

/-- Relative absorption inside a parent carrier is absorption between
the corresponding two subuniverses of the ambient algebra. -/
theorem ambient_absorption {X : StrategyCarrier m} {B C : Subalg X} (sub : C.elts ⊆ B.elts)
    (ab : Absorbing (algebra B.alg) (Subtype.val ⁻¹' C.elts) Set.univ) :
    Absorbing (algebra X) C.elts B.elts := by
  obtain ⟨k,pos,_,_,_,t,h⟩ := ab
  refine ⟨k,pos,sub,C.closed,B.closed,t,fun x j inside good => ?_⟩
  let y (i) : B.alg := ⟨x i,inside i⟩
  have map : B.alg.Hom X Subtype.val := fun _ _ => rfl
  have out : (t.eval (algebra B.alg) y).val ∈ C.elts := h y j (fun _ => trivial) good
  exact (hom_term map t y) ▸ out

theorem AbsorptionChain.absorbs {X : StrategyCarrier m} {B C : Subalg X}
    (h : AbsorptionChain C B) : Absorbing (algebra X) C.elts B.elts := by
  induction h with
  | refl U =>
    exact ⟨1,by decide,Set.Subset.rfl,U.closed,U.closed,.var 0,fun _ _ global _ => global 0⟩
  | cons type edge _ ih =>
    obtain ⟨_,sub,_,typed⟩ := edge
    apply absorbing_trans _ ih
    apply ambient_absorption sub.subset
    rcases type with rfl | rfl
    · exact ⟨2,typed⟩
    · exact typed.absorbs

/-- For a reflexive relation, the equivalence closure and the left link
congruence coincide. -/
theorem eqv_iff_overlap {M : Alg S A} {R : A → A → Prop} (cl : Compatible M M R)
    (diag : ∀ a, R a a) (a b : A) : EqvGen R a b ↔ ∃ n, overlapPower R n a b := by
  let sd : Subdirect R := ⟨fun x => ⟨x,diag x⟩,fun x => ⟨x,diag x⟩⟩
  let δ := linkedCongruence cl sd
  constructor
  · intro p; change δ.r a b
    induction p with
    | rel a b e => exact ⟨0,b,e,diag b⟩
    | refl => exact δ.refl _
    | symm _ _ _ ih => exact δ.symm ih
    | trans _ _ _ _ _ l r => exact δ.trans l r
  · rintro ⟨n,h⟩; induction n generalizing a b with
    | zero => obtain ⟨c,l,r⟩ := h; exact .trans _ _ _ (.rel _ _ l) (.symm _ _ (.rel _ _ r))
    | succ n ih => obtain ⟨c,l,r⟩ := h; exact .trans _ _ _ (ih _ _ l) (.symm _ _ (ih _ _ r))

end ZhukCSP.Simplified
