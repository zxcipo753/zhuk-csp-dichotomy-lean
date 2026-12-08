import ZhukCSP.UniformStrongSteps
import ZhukCSP.MinimalProjections

namespace ZhukCSP

/-- Choose minimal common-term absorbers on the actual domain algebras.
When the original solutions are subdirect, the reduced solutions are also
subdirect. The product argument is applied to the full solution relation. -/
theorem subdirect_minimal_binary [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (cl : ∀ r, (net r).CompatibleOn D w) (sd : SolutionsSubdirect net D) (inh : ∀ v, ∃ a, (v,a) ∈ D)
    {u} {B : Set (DomainAt D u)} (ne : B.Nonempty) (abs : BinaryAbsorbs (singleAlg (w u)) B) :
    ∃ (t : Term (oneOpSig m) (Fin 2)) (F : Domains V A), F ⊆ D ∧ SolutionsSubdirect net F ∧
      (∀ v, ∃ a, (v,a) ∈ F) ∧ domainFiber D F u ⊆ B ∧
      ∀ v, Minimal (fun U => BinaryBlock (singleAlg (w v)) t U Set.univ) (domainFiber D F v) := by
  classical
  obtain ⟨_,sub,closed,ambient,t,abs⟩ := abs
  let P (v) (U : Set (DomainAt D v)) := BinaryBlock (singleAlg (w v)) t U Set.univ
  have chooseAt (v) : ∃ U : Set (DomainAt D v), Minimal (P v) U ∧
      (v = u → ∀ a ∈ U, a.val ∈ Subtype.val '' B) := by
    by_cases e : v=u
    · subst v
      obtain ⟨U,le,h⟩ := exists_minimal_subset (P := P u) (U := B) ⟨ne,sub,closed,ambient,abs⟩
      exact ⟨U,h,fun _ a ha => ⟨a,le ha,rfl⟩⟩
    · obtain ⟨a,ha⟩ := inh v
      have full : P v Set.univ := full_binary_block t ⟨⟨a,ha⟩,trivial⟩ (fun _ _ _ => trivial)
      obtain ⟨U,_,h⟩ := exists_minimal_subset full
      exact ⟨U,h,fun f => (e f).elim⟩
  choose C hC atU using chooseAt
  let F := boxDomains D C
  have le : F ⊆ D := Finset.filter_subset ..
  have eqn (v) : domainFiber D F v = C v := Set.ext (fun a => mem_boxDomains a)
  let f (v : V) (x : tableSolutions net D) := x.val v
  have hom (v) : AlgHom (singleAlg (subOp (tableSolutions_closed cl))) (singleAlg (w v)) (f v) :=
    fun _ _ => rfl
  have onto := solution_eval_onto sd
  have meet (v) : ∃ x ∈ tableSolutions net D, x v ∈ C v := by
    obtain ⟨a,ha⟩ := (hC v).1.inhabited
    obtain ⟨x,h⟩ := onto v a
    exact ⟨x.val,x.property,(congrArg (fun b => b ∈ C v) h).mpr ha⟩
  obtain ⟨x,hx,fits⟩ := binary_absorbing_box (fun v => singleAlg (w v)) C (tableSolutions net D)
    (fun _ => Set.univ) (by obtain ⟨x,h,_⟩ := meet u; exact ⟨x,h⟩) (fun _ _ _ => trivial)
    meet (tableSolutions_closed cl) t (fun v => (hC v).1.absorbs)
  let U : Set (tableSolutions net D) := {z | ∀ v, f v z ∈ C v}
  have box := binary_term_box hom (fun v => (hC v).1) (show U.Nonempty from ⟨⟨x,hx⟩,fits⟩)
  refine ⟨t,F,le,?_,fun v => ⟨(x v).val,(mem_boxDomains _).mpr (fits v)⟩,?_,
    fun v => (eqn v).symm ▸ hC v⟩
  · intro v a ha
    have ha' : (⟨a,le ha⟩ : DomainAt D v) ∈ C v := (mem_boxDomains _).mp ha
    have back : C v ⊆ f v '' U := (hC v).2 (binary_term_image (hom v) (onto v) box)
      (by rintro _ ⟨z,hz,rfl⟩; exact hz v)
    obtain ⟨z,hz,e⟩ := back ha'
    exact ⟨z.val.values,⟨fun j => (mem_boxDomains _).mpr (hz j),z.property⟩,congrArg Subtype.val e⟩
  · rw [eqn]; intro a ha
    obtain ⟨b,hb,e⟩ := atU u rfl a ha
    exact (Subtype.ext e : b=a) ▸ hb

end ZhukCSP
