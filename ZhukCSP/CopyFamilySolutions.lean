import ZhukCSP.SeparatedCopyFamily
import ZhukCSP.FreshCornerAssignments

namespace ZhukCSP.CopyFamily

variable {B H K J L A : Type} {G : K → CopyFormula B} {F : CopyFormula B}
    {N : J → Table B A} {U : L → Table (B ⊕ H) A}
    {D : Domains (B ⊕ H) A} {E : Domains (All G F H) A}
    (dom : ∀ v a, (v,a) ∈ E ↔ (parent G F v,a) ∈ D)

def publicTuple (a : (x : Outer G H) → DomainAt E (.inl x)) : (i : B) → DomainAt D (.inl i) :=
  fun i => ⟨(a (publicName G i)).val,(dom _ _).mp (a (publicName G i)).property⟩

theorem chosen_boundary (a : (x : Outer G H) → DomainAt E (.inl x)) :
    a ∈ boundaryRelation (chosen G F U) E ↔ publicTuple dom a ∈ F.defines (boundaryRelation U D) := by
  rw [F.defines_iff_aux]
  constructor
  · rintro ⟨z,rows⟩
    refine ⟨fun h => ⟨(z h).val,(dom _ _).mp (z h).property⟩,fun r j => ?_⟩
    have e (t : B ⊕ F.Aux H) : Sum.elim (fun i => (publicTuple dom a i).val) (fun h => (z h).val) t =
        Sum.elim (fun x => (a x).val) (fun h => (z h).val) (chosenSite G F t) := by cases t <;> rfl
    exact (congrArg (U j).Satisfied (funext (fun v => e (F.atRow r v)))).mpr (rows (r,j))
  · rintro ⟨z,rows⟩
    refine ⟨fun h => ⟨(z h).val,(dom _ _).mpr (z h).property⟩,fun ⟨r,j⟩ => ?_⟩
    have e (t : B ⊕ F.Aux H) : Sum.elim (fun x => (a x).val) (fun h => (z h).val) (chosenSite G F t) =
        Sum.elim (fun i => (publicTuple dom a i).val) (fun h => (z h).val) t := by cases t <;> rfl
    exact (congrArg (U j).Satisfied (funext (fun v => e (F.atRow r v)))).mpr (rows r j)

theorem others_satisfied (a : (x : Outer G H) → DomainAt E (.inl x))
    (rows : ∀ j, (others G N U j).Satisfied (fun x => (a x).val)) (k : K) :
    publicTuple dom a ∈ (G k).defines (boundaryRelation U D) := by
  apply ((G k).defines_iff_aux U D _).mpr
  refine ⟨fun h => ⟨(a (.inr ⟨k,h⟩)).val,(dom _ _).mp (a (.inr ⟨k,h⟩)).property⟩,fun r j => ?_⟩
  have e (t : B ⊕ (G k).Aux H) :
      Sum.elim (fun i => (publicTuple dom a i).val) (fun h => (a (.inr ⟨k,h⟩)).val) t =
        (a (auxSite G k t)).val := by cases t <;> rfl
  exact (congrArg (U j).Satisfied (funext (fun v => e ((G k).atRow r v)))).mpr (rows (.inr ⟨k,r,j⟩))

/-- Each formula obtains its own witnesses. Only the original public tuple
is shared. Unused source names may take arbitrary values in their domains. -/
theorem realize_others (live : ∀ v, Nonempty (DomainAt D v))
    (a : (i : B) → DomainAt D (.inl i)) (out : ∀ j, (N j).Satisfied (fun i => (a i).val))
    (rest : ∀ k, a ∈ (G k).defines (boundaryRelation U D)) :
    ∃ b : (x : Outer G H) → DomainAt E (.inl x), publicTuple dom b = a ∧
      ∀ j, (others G N U j).Satisfied (fun x => (b x).val) := by
  classical
  choose z hz using fun k => ((G k).defines_iff_aux U D a).mp (rest k)
  let values (v : Outer G H) : DomainAt D (outerParent G v) :=
    match v with
    | .inl (.inl i) => a i
    | .inl (.inr h) => Classical.choice (live (.inr h))
    | .inr ⟨k,h⟩ => z k h
  let b (v : Outer G H) : DomainAt E (.inl v) := ⟨(values v).val,(dom _ _).mpr (values v).property⟩
  refine ⟨b,rfl,fun j => ?_⟩
  cases j with
  | inl j => exact out j
  | inr q =>
    obtain ⟨k,r,j⟩ := q
    have e (t : B ⊕ (G k).Aux H) : (b (auxSite G k t)).val =
        Sum.elim (fun i => (a i).val) (fun h => (z k h).val) t := by cases t <;> rfl
    exact (congrArg (U j).Satisfied (funext (fun v => e ((G k).atRow r v)))).mpr (hz k r j)

end ZhukCSP.CopyFamily
