import ZhukCSP.StrongTreeClosure

namespace ZhukCSP.Simplified

/-- A single occurrence tree compares every chosen box. The different
prunings may have entirely different witnessing trees before conjunction. -/
theorem uniform_class_tree {J V A Q : Type} [Fintype J] [Fintype A] [Fintype Q] [DecidableEq A] [DecidableEq V]
    (net : J → Table V A) (box : Q → Domains V A) (v : V) :
    ∃ t : SupportTree net v, ∀ q a, t.Holds (box q) a ↔ (v,a) ∈ enforce net (box q) := by
  classical
  choose t eqn using fun q => enforce_tree_domains net (box q) v
  let combine (L : List Q) := L.foldr (fun q s => SupportTree.meet (t q) s) (.leaf v)
  have law (L) (D : Domains V A) (a) : (combine L).Holds D a ↔ (v,a) ∈ D ∧ ∀ q ∈ L, (t q).Holds D a := by
    induction L with
    | nil => simp [combine,SupportTree.Holds]
    | cons q L ih =>
      change ((t q).Holds D a ∧ (combine L).Holds D a) ↔ _
      rw [ih,List.forall_mem_cons]; tauto
  let L := (Finset.univ : Finset Q).toList
  refine ⟨combine L,fun q a => ⟨fun h => (eqn q a).mpr (((law L _ a).mp h).2 q (by simp [L])),fun h => ?_⟩⟩
  have spec := enforce_spec net (box q)
  exact (law L _ a).mpr ⟨spec.1 h,fun j _ => (t j).supported spec.1 spec.2.1 h⟩

/-- Select the coverings in structural Case 2, Subcase 1 of 41. Every
preceding cover realizes the final class. The last cover is crucial at
that class, and no eligible class survives the entire list. -/
theorem class_cover_sequence {Q K : Type} [Finite Q] (ok : Set Q) (spec : K → Set Q)
    (mark : K → Q → Prop) (hit : ok.Nonempty)
    (choose : ∀ q ∈ ok, ∃ k, mark k q ∧ q ∉ spec k) :
    ∃ (before : List K) (last : K) (q : Q), q ∈ ok ∧ (∀ j ∈ before, q ∈ spec j) ∧ mark last q ∧
      q ∉ spec last ∧ ¬ ∃ a ∈ ok, (∀ j ∈ before, a ∈ spec j) ∧ a ∈ spec last := by
  classical
  let _ := Fintype.ofFinite Q
  have aux (U : Finset Q) (inc : ∀ q ∈ U, q ∈ ok) (ne : U.Nonempty) :
      ∃ (before : List K) (last : K) (q : Q), q ∈ U ∧ (∀ j ∈ before, q ∈ spec j) ∧ mark last q ∧
        q ∉ spec last ∧ ¬ ∃ a ∈ U, (∀ j ∈ before, a ∈ spec j) ∧ a ∈ spec last := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      obtain ⟨q,uq⟩ := ne
      obtain ⟨k,mk,out⟩ := choose q (inc q uq)
      let T := U.filter (· ∈ spec k)
      by_cases tn : T.Nonempty
      · have small : T ⊂ U := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset ..,fun e => out ((Finset.mem_filter.mp (show q ∈ T from e.symm ▸ uq)).2)⟩
        obtain ⟨L,last,b,bt,prev,marked,absent,dead⟩ := ih T small (fun j hj => inc j (Finset.mem_filter.mp hj).1) tn
        refine ⟨k::L,last,b,(Finset.mem_filter.mp bt).1,List.forall_mem_cons.mpr ⟨(Finset.mem_filter.mp bt).2,prev⟩,
          marked,absent,fun ⟨a,au,good,final⟩ => ?_⟩
        exact dead ⟨a,Finset.mem_filter.mpr ⟨au,(List.forall_mem_cons.mp good).1⟩,(List.forall_mem_cons.mp good).2,final⟩
      · exact ⟨[],k,q,uq,by simp,mk,out,fun ⟨a,au,_,ak⟩ => tn ⟨a,Finset.mem_filter.mpr ⟨au,ak⟩⟩⟩
  obtain ⟨q,hq⟩ := hit
  simpa using aux ok.toFinset (by simp) ⟨q,Set.mem_toFinset.mpr hq⟩

end ZhukCSP.Simplified
