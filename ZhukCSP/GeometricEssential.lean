import ZhukCSP.CentralBoxes

namespace ZhukCSP.Simplified

/-- Double the middle columns of an essential relation. The choice of
the exceptional endpoint also excludes the square of its entire fibre. -/
theorem geometric_double [Fintype A] {w : Op A m} (idem : Idempotent w) {C : Set A}
    (hc : Central (singleAlg w) C) {I : Type} (r : EssentialBlock w C I) :
    Nonempty (EssentialBlock w C (I ⊕ I)) := by
  let M := singleAlg w
  let E : Set A := {z | ∃ x y, r.rel x y z ∧ x ∈ C ∧ ∀ j, y j ∈ C}
  obtain ⟨_,abs⟩ := hc.absorbs
  have closed : IsSubuniverse M E := by
    intro s z hz; choose x y hr hx hy using hz
    exact ⟨w x,_,r.closed _ _ _ hr,abs.2.2.1 () _ hx,fun i => abs.2.2.1 () _ (fun j => hy j i)⟩
  obtain ⟨a,y,z,hr,ha,hy⟩ := r.rightHit
  obtain ⟨b,⟨xb,yb,hrb,hxb,hyb⟩,avoid⟩ := cross_avoids_subalgebra (M := M) (fun _ => idem) hc closed
    ⟨z,a,y,hr,ha,hy⟩ (fun d ⟨x,t,h,ca,ct⟩ => r.miss x t d h ca ct)
  let P (u v : A) := (u,v) ∈ generated (M.prod M) (arms C b)
  let rel (a : A) (t : (I ⊕ I) → A) (d : A) :=
    ∃ u v, r.rel a (t ∘ Sum.inl) u ∧ r.rel d (t ∘ Sum.inr) v ∧ P u v
  have combine {a u} {y : I → A} (h : r.rel a y u) (cu : u ∈ C) : rel a (Sum.elim y yb) xb :=
    ⟨u,b,h,hrb,generated_contains _ _ (Or.inr ⟨cu,rfl⟩)⟩
  have combine' {a u} {y : I → A} (h : r.rel a y u) (cu : u ∈ C) : rel xb (Sum.elim yb y) a :=
    ⟨b,u,hrb,h,generated_contains _ _ (Or.inl ⟨rfl,cu⟩)⟩
  refine ⟨⟨rel,?_,?_,?_,?_,?_⟩⟩
  · intro a t d h; choose u v h₁ h₂ pp using h
    exact ⟨w u,w v,r.closed _ _ _ h₁,r.closed _ _ _ h₂,generated_closed (M.prod M) _ () (fun i => (u i,v i)) pp⟩
  · rintro a t d ⟨u,v,h₁,h₂,pp⟩ ca ct cd
    exact avoid u ⟨a,_,h₁,ca,fun i => ct (.inl i)⟩ v ⟨d,_,h₂,cd,fun i => ct (.inr i)⟩ pp
  · obtain ⟨a,y,u,hr,hy,hu⟩ := r.leftHit
    exact ⟨a,_,xb,combine hr hu,fun j => by cases j <;> first | apply hy | apply hyb,hxb⟩
  · obtain ⟨a,y,u,hr,hy,hu⟩ := r.leftHit
    exact ⟨xb,_,a,combine' hr hu,hxb,fun j => by cases j <;> first | apply hy | apply hyb⟩
  · rintro (i|i) <;> obtain ⟨a,y,u,hr,ca,cu,hy⟩ := r.middleHit i
    · refine ⟨a,_,xb,combine hr cu,ca,hxb,?_⟩
      rintro (j|j) hj
      · exact hy j (fun e => hj (congrArg Sum.inl e))
      · exact hyb _
    · refine ⟨xb,_,a,combine' hr cu,hxb,ca,?_⟩
      rintro (j|j) hj
      · exact hyb _
      · exact hy j (fun e => hj (congrArg Sum.inr e))


/-- Iterated doubling contradicts a finite absorption term once there are enough
different middle coordinates to assign one exceptional position to each input. -/
theorem geometric_no_essential_triple [Fintype A] {w : Op A m} {C : Set A} (idem : Idempotent w) (hc : Central (singleAlg w) C) :
    IsEmpty (EssentialBlock w C Unit) := by
  classical
  constructor; intro r
  have large (l : Nat) : ∃ (I : Type) (f : Fintype I), l+1 ≤ Fintype.card I ∧ Nonempty (EssentialBlock w C I) := by
    induction l with
    | zero => exact ⟨Unit,inferInstance,by decide,⟨r⟩⟩
    | succ l ih =>
      obtain ⟨I,_,h,⟨q⟩⟩ := ih
      exact ⟨I ⊕ I,inferInstance,by rw [Fintype.card_sum]; omega,geometric_double idem hc q⟩
  obtain ⟨k,hk,_,sub,_,t,ht⟩ := hc.absorbs
  obtain ⟨I,_,h,⟨q⟩⟩ := large k
  let e (j : Fin k) := (Fintype.equivFin I).symm (j.castLE (by omega))
  have inj : Function.Injective e := by
    intro j j' he
    exact Fin.ext (congrArg (fun z : Fin (Fintype.card I) => z.val) ((Fintype.equivFin I).symm.injective he))
  choose x y z hr hx hz hy using fun j : Fin k => q.middleHit (e j)
  have block (u : Term (oneOpSig m) (Fin k)) :
      q.rel (u.eval (singleAlg w) x) (fun i => u.eval (singleAlg w) (fun j => y j i))
        (u.eval (singleAlg w) z) := by
    induction u with
    | var j => exact hr j
    | app s args ih => exact q.closed _ _ _ ih
  apply q.miss _ _ _ (block t) (term_closed sub t _ hx) _ (term_closed sub t _ hz)
  intro i
  by_cases he : ∃ j, i = e j
  · obtain ⟨j,rfl⟩ := he
    exact ht _ j (fun _ => Set.mem_univ _) (fun j' hne => hy j' _ (fun eqn => hne (inj eqn.symm)))
  · exact term_closed sub t _ (fun j => hy j i (fun eqn => he ⟨j,eqn⟩))


end ZhukCSP.Simplified
