import ZhukCSP.CopyFamilySolutions

namespace ZhukCSP.CopyFamily

variable {B H K J L A : Type} {G : K → CopyFormula B} {F : CopyFormula B}
    {N : J → Table B A} {U : L → Table (B ⊕ H) A}
    {D : Domains (B ⊕ H) A} {E : Domains (All G F H) A}
    (dom : ∀ v a, (v,a) ∈ E ↔ (parent G F v,a) ∈ D)

def liftedCut (G : K → CopyFormula B) (cut : Set B) : Set (Outer G H) :=
  fun v => match v with | .inl (.inl i) => i ∈ cut | _ => False

theorem public_splice (cut : Set B) (a b : (x : Outer G H) → DomainAt E (.inl x)) :
    publicTuple dom (spliceTuple (liftedCut G cut) a b) =
      spliceTuple cut (publicTuple dom a) (publicTuple dom b) := by
  classical
  funext i
  have e : publicName (H := H) G i ∈ liftedCut G cut ↔ i ∈ cut := Iff.rfl
  by_cases h : i ∈ cut <;> simp [publicTuple,spliceTuple,e,h]

theorem lift_corner (cut : Set B) (a : (x : Outer G H) → DomainAt E (.inl x))
    (hit : publicTuple dom a ∈ cornerExtension cut (F.defines (boundaryRelation U D))) :
    a ∈ cornerExtension (liftedCut G cut) (boundaryRelation (chosen G F U) E) := by
  obtain ⟨b,first,mid,last⟩ := hit
  let t (v : Outer G H) : DomainAt E (.inl v) :=
    match v with
    | .inl (.inl i) => ⟨(b i).val,(dom _ _).mpr (b i).property⟩
    | .inl (.inr h) => a (.inl (.inr h))
    | .inr q => a (.inr q)
  have e : publicTuple dom t = b := rfl
  refine ⟨t,(chosen_boundary dom _).mpr ?_,(chosen_boundary dom t).mpr (e ▸ mid),(chosen_boundary dom _).mpr ?_⟩
  · rwa [public_splice,e]
  · rwa [public_splice,e]

include dom in
/-- A simultaneous solution of the family gives the same boundary tuple
for the exterior rows, the selected formula, and every remaining formula. -/
theorem extract_family {s} (h : NetworkSolution (CornerNetwork.base (others G N U) (chosen G F U)) E s) :
    ∃ a : (i : B) → DomainAt D (.inl i), (∀ j, (N j).Satisfied (fun i => (a i).val)) ∧
      a ∈ F.defines (boundaryRelation U D) ∧ ∀ k, a ∈ (G k).defines (boundaryRelation U D) := by
  let t (v : Outer G H) : DomainAt E (.inl v) := ⟨_,h.1 (.inl v)⟩
  have rest (j) : (others G N U j).Satisfied (fun v => (t v).val) := h.2 (.inl j)
  refine ⟨publicTuple dom t,fun j => rest (.inl j),(chosen_boundary dom t).mp ?_,others_satisfied dom t rest⟩
  exact (boundaryRelation_iff _).mpr ⟨s,⟨h.1,fun r => h.2 (.inr r)⟩,fun _ => rfl⟩

end ZhukCSP.CopyFamily
