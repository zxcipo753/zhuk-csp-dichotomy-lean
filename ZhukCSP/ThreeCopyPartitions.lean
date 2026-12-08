import ZhukCSP.KeyTupleCovers
import ZhukCSP.ThreeCopy
import Mathlib.Tactic.FinCases

namespace ZhukCSP

variable {I : Type} {A : I → Type}

noncomputable def spliceTuple (L : Set I) (x y : (i : I) → A i) (i : I) : A i := by
  classical exact if i ∈ L then x i else y i

/-- Missing corners along an arbitrary partition of the boundary variables. -/
def cornerExtension (L : Set I) (R : Set ((i : I) → A i)) : Set ((i : I) → A i) :=
  {x | ∃ y, spliceTuple L x y ∈ R ∧ y ∈ R ∧ spliceTuple L y x ∈ R}

theorem cornerExtension_contains (L : Set I) (R : Set ((i : I) → A i)) : R ⊆ cornerExtension L R := by
  intro x hx
  have e : spliceTuple L x x = x := by funext i; simp [spliceTuple]
  exact ⟨x,e.symm ▸ hx,hx,e.symm ▸ hx⟩

/-- Three fresh occurrences use one shared copy of each existential boundary
variable. The middle row uses copies on both sides of the cut. -/
noncomputable def cornerFormula (L : Set I) : CopyFormula I := by
  classical
  exact ⟨fun _ => Unit,Fin 3,fun _ => inferInstance,inferInstance,
    fun j i => if (j = 0 ∧ i ∈ L) ∨ (j = 2 ∧ i ∉ L) then none else some ()⟩

theorem cornerFormula_defines (L : Set I) (R : Set ((i : I) → A i)) :
    (cornerFormula L).defines R = cornerExtension L R := by
  classical
  have first (x y : (i : I) → A i) : (cornerFormula L).read x (fun i _ => y i) (0 : Fin 3) = spliceTuple L x y := by
    funext i; by_cases h : i ∈ L <;> simp [Option.elim,CopyFormula.read,cornerFormula,spliceTuple,h]
  have middle (x y : (i : I) → A i) : (cornerFormula L).read x (fun i _ => y i) (1 : Fin 3) = y := by
    funext i; simp [Option.elim,CopyFormula.read,cornerFormula]
  have lastRow (x y : (i : I) → A i) : (cornerFormula L).read x (fun i _ => y i) (2 : Fin 3) = spliceTuple L y x := by
    funext i; by_cases h : i ∈ L <;> simp [Option.elim,CopyFormula.read,cornerFormula,spliceTuple,h]
  ext x
  constructor
  · rintro ⟨h,rows⟩
    let y (i) := h i ()
    have rows' (j : Fin 3) : (cornerFormula L).read x (fun i _ => y i) j ∈ R := rows j
    exact ⟨y,(congrArg (· ∈ R) (first x y)).mp (rows' 0),
      (congrArg (· ∈ R) (middle x y)).mp (rows' 1),(congrArg (· ∈ R) (lastRow x y)).mp (rows' 2)⟩
  · rintro ⟨y,hy,h,hy'⟩
    refine ⟨fun i _ => y i,?_⟩
    change ∀ j : Fin 3, (cornerFormula L).read x (fun i _ => y i) j ∈ R
    exact Fin.forall_fin_succ.mpr ⟨(congrArg (· ∈ R) (first x y)).mpr hy,
      Fin.forall_fin_two.mpr ⟨(congrArg (· ∈ R) (middle x y)).mpr h,(congrArg (· ∈ R) (lastRow x y)).mpr hy'⟩⟩

/-- Read the same construction using the binary three-copy relation on
the two products of column domains. -/
theorem cornerExtension_iff_threeCopy (L : Set I) (R : Set ((i : I) → A i)) (x : (i : I) → A i) :
    x ∈ cornerExtension L R ↔ ThreeCopy (fun a b => spliceTuple L a b ∈ R) x x := by
  classical
  have diag (y : (i : I) → A i) : spliceTuple L y y = y := by funext i; simp [spliceTuple]
  constructor
  · rintro ⟨y,h1,h2,h3⟩; exact ⟨y,y,h1,by change spliceTuple L y y ∈ R; rwa [diag],h3⟩
  · rintro ⟨a,b,h1,h2,h3⟩
    have left : spliceTuple L x (spliceTuple L a b) = spliceTuple L x b := by
      funext i; by_cases h : i ∈ L <;> simp [spliceTuple,h]
    have right : spliceTuple L (spliceTuple L a b) x = spliceTuple L a x := by
      funext i; by_cases h : i ∈ L <;> simp [spliceTuple,h]
    exact ⟨spliceTuple L a b,left.symm ▸ h1,h2,right.symm ▸ h3⟩

end ZhukCSP
