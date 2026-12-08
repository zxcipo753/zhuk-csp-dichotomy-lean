import ZhukCSP.RankedSubnetworkCases
import ZhukCSP.AffineCornerCompletion

namespace ZhukCSP

/-- A single term can repair a cut even if its two Mal'tsev laws hold on
different sorts. Only the first law is used on the cut, and only the second
on its complement. No identity is required on existential coordinates. -/
theorem corner_eq_of_boundary_term {I : Type} {X : I → Type} {w : ∀ i, Op (X i) k}
    {R : Set ((i : I) → X i)} (cl : IsSubuniverse (singleAlg (piOp w)) R)
    (cut : Set I) (t : Term (oneOpSig k) (Fin 3))
    (left : ∀ i ∈ cut, ∀ a b, t.eval (singleAlg (w i)) ![a,b,b] = a)
    (right : ∀ i ∉ cut, ∀ a b, t.eval (singleAlg (w i)) ![b,b,a] = a) : cornerExtension cut R = R := by
  classical
  apply Set.Subset.antisymm _ (cornerExtension_contains ..)
  rintro x ⟨y,first,mid,last⟩
  let d := ![spliceTuple cut x y,y,spliceTuple cut y x]
  have good : ∀ j, d j ∈ R := Fin.forall_fin_succ.mpr ⟨first,Fin.forall_fin_two.mpr ⟨mid,last⟩⟩
  have eqn : t.eval (singleAlg (piOp w)) d = x := by
    funext i
    have h : AlgHom (singleAlg (piOp w)) (singleAlg (w i)) (fun a => a i) := fun _ _ => rfl
    change (fun a : (j : I) → X j => a i) _ = _
    refine (hom_term h t d).trans ?_
    by_cases hi : i ∈ cut
    · have e : (fun a : (j : I) → X j => a i) ∘ d = ![x i,y i,y i] := by
        funext j; fin_cases j <;> simp [d,spliceTuple,hi]
      rw [e]; exact left i hi _ _
    · have e : (fun a : (j : I) → X j => a i) ∘ d = ![y i,y i,x i] := by
        funext j; fin_cases j <;> simp [d,spliceTuple,hi]
      rw [e]; exact right i hi _ _
  exact eqn ▸ term_closed cl t d good

/-- All cuts in the 9.5 separating family are rectangular without an
induction hypothesis if the exposed sorts have a common Mal'tsev term. -/
theorem rectangular_key_family_of_boundary_term {B H J L A : Type} [Finite B] [Finite H] [Finite A]
    {N : J → Table B A} {U : L → Table (B ⊕ H) A} {D : Domains (B ⊕ H) A}
    {w : ∀ v, Op (DomainAt D v) (m+2)} (cl : ∀ r, (U r).CompatibleOn D w)
    (t : Term (oneOpSig (m+2)) (Fin 3)) (law : ∀ i : B, IsMalcev (fun a => t.eval (singleAlg (w (.inl i))) a))
    (sd : CoordinateSubdirect (boundaryRelation U D))
    (live : ∃ a : (i : B) → DomainAt D (.inl i), ∀ j, (N j).Satisfied (fun i => (a i).val))
    (bad : ¬ ∃ s, NetworkSolution (CornerNetwork.base N U) D s) : RectangularKeyFamily N U D := by
  let X := {a : (i : B) → DomainAt D (.inl i) | ∀ j, (N j).Satisfied (fun i => (a i).val)}
  have miss : Disjoint X (boundaryRelation U D) := by
    apply Set.disjoint_left.mpr
    intro a ha h
    obtain ⟨s,hs,e⟩ := (boundaryRelation_iff _).mp h
    exact bad ⟨s,hs.1,Sum.rec (fun j => (congrArg (N j).Satisfied (funext e)).mpr (ha j)) hs.2⟩
  obtain ⟨K,fin,ne,F,none,each⟩ := separating_key_subnetworks U D X sd live miss
  refine ⟨K,fin,ne,F,none,fun k => ?_⟩
  obtain ⟨sub,_,a,ha,key,rest,_⟩ := each k
  exact ⟨sub,⟨a,ha,key,rest⟩,fun cut => corner_eq_of_boundary_term
    ((F k).defines_closed (boundaryRelation_closed cl)) cut t
    (fun i _ a b => (law i a b).1) (fun i _ a b => (law i a b).2)⟩

end ZhukCSP
