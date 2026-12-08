import ZhukCSP.OccurrenceFormulas
import ZhukCSP.TypedFactorImages
import ZhukCSP.MinimalTableReductions

namespace ZhukCSP.Simplified

variable {I : Type} [Fintype I] {X Z : StrategyCarrier m} [Nonempty X] {Y : I → StrategyCarrier m}
    [∀ i, Nonempty (Y i)] {f : ∀ i, X → Y i}

/-- Corollary 18(m1). A nonempty MT box projects to the same type on an S-free parent. -/
theorem subdirect_dividing_projection {g : X → Z} (hg : X.Hom Z g) (sur : Function.Surjective g)
    {B C : ∀ i, Subalg (Y i)} (hom : ∀ i, X.Hom (Y i) (f i)) (onto : ∀ i, Function.Surjective (f i))
    (base : ∀ i, Strong (B i) (Subalg.full (Y i))) {T} (st : ∀ i, MultiStep T (C i) (B i))
    (hit : ∃ x, ∀ i, f i x ∈ (C i).elts) (U : Subalg Z) (free : SFree U.alg)
    (rangeU : ∀ y, y ∈ U.elts ↔ ∃ x, (∀ i, f i x ∈ (B i).elts) ∧ g x = y) :
    MultiStep T ((subdirectBox C hom onto hit).image hg) U := by
  obtain ⟨old,root,multi⟩ := subdirect_multi_box hom onto base st hit
  have e : (subdirectBox B hom onto old).image hg = U := Subalg.ext (Set.ext (fun y => (rangeU y).symm))
  exact e ▸ typed_multi_image hg sur root (e.symm ▸ free) multi

/-- Lemma 31 for all three dividing types on one-consistent ambient tables. Rows preserve equality
between repeated occurrences of a variable. No separation of individual parent
values by the ambient dividing congruences is needed. -/
theorem minimal_dividing_consistency [Fintype A] {T : DividingType} {net : J → Table V A} {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) (m+2)} (hw : ∀ v, SpecialWNU (w v))
    (cl : ∀ r, (net r).CompatibleOn D w) (ambient : OneConsistent net D)
    [∀ v, Nonempty (DomainAt D v)] (B C : ∀ v, Subalg (domainAlg hw v))
    (base : ∀ v, Strong (B v) (Subalg.full (domainAlg hw v)))
    (parent : OneConsistent net (boxDomains D (fun v => (B v).elts)))
    (free : ∀ v, SFree (B v).alg) (minimal : ∀ v, MinimalMulti T (C v) (B v)) :
    let E := boxDomains D (fun v => (C v).elts)
    (∃ r, ¬ ∃ row, (net r).Valid E row) ∨ OneConsistent net E := by
  classical
  have multi (v) : MultiStep T (C v) (B v) := by
    obtain ⟨P,eqn,st⟩ := (minimal v).1
    exact (Subalg.ext eqn : P = C v) ▸ st
  apply minimal_table_projection hw B C minimal
  intro r occ i
  let q := net r
  let S : StrategyStage V A m := ⟨D,w,hw⟩
  let atom := StrategyStage.OccurrenceFormula.atom (S := S) q (cl r)
  let _ : Nonempty (Fin q.arity) := ⟨i⟩
  let rows := {x : q.Local D | (fun j => (x j).val) ∈ atom.rows}
  let W : StrategyCarrier m := ⟨rows,Fintype.ofFinite _,subOp atom.closed,
    special_wnu_subOp (special_wnu_pi (fun j => hw (q.scope j))) atom.closed⟩
  let ev (j : Fin q.arity) (x : W) : domainAlg hw (q.scope j) := x.val j
  have hom (j) : W.Hom (domainAlg hw (q.scope j)) (ev j) := fun _ _ => rfl
  have sur (j) : Function.Surjective (ev j) := by
    intro b
    obtain ⟨t,vt,e⟩ := ambient _ b.property r j rfl
    exact ⟨⟨(fun j => ⟨t j,vt.2.1 j⟩),⟨vt.1,vt.2.2⟩⟩,Subtype.ext e⟩
  have boxRow (P : ∀ v, Subalg (domainAlg hw v)) (t) (v : q.Valid (boxDomains D (fun v => (P v).elts)) t) :
      ∃ x : W, (∀ j, ev j x ∈ (P (q.scope j)).elts) ∧ ∀ j, (ev j x).val = t j := by
    let z (j) : DomainAt D (q.scope j) := ⟨t j,(Finset.mem_filter.mp (v.2.1 j)).1⟩
    exact ⟨⟨z,v.1,v.2.2⟩,fun j => (mem_boxDomains (z j)).mp (v.2.1 j),fun _ => rfl⟩
  obtain ⟨t,vt⟩ := occ
  obtain ⟨x,good,_⟩ := boxRow C t vt
  let _ : Nonempty W := ⟨x⟩
  let P := subdirectBox (fun j => C (q.scope j)) hom sur ⟨x,good⟩
  have rangeB (y) : y ∈ (B (q.scope i)).elts ↔
      ∃ x : W, (∀ j, ev j x ∈ (B (q.scope j)).elts) ∧ ev i x = y := by
    constructor
    · intro by'
      obtain ⟨t,vt,e⟩ := parent _ ((mem_boxDomains y).mpr by') r i rfl
      obtain ⟨z,hz,val⟩ := boxRow B t vt
      exact ⟨z,hz,Subtype.ext ((val i).trans e)⟩
    · rintro ⟨z,h,rfl⟩; exact h i
  refine ⟨P.image (hom i),?_,subdirect_dividing_projection (hom i) (sur i) hom sur
    (fun j => base (q.scope j)) (fun j => multi (q.scope j)) ⟨x,good⟩ _ (free _) rangeB⟩
  ext y; constructor
  · rintro ⟨z,h,ez⟩
    exact ⟨fun j => (ev j z).val,⟨z.property.1,fun j => (mem_boxDomains (ev j z)).mpr (h j),z.property.2⟩,
      congrArg Subtype.val ez⟩
  · rintro ⟨s,vs,se⟩; obtain ⟨z,hz,ez⟩ := boxRow C s vs
    exact ⟨z,hz,Subtype.ext ((ez i).trans se)⟩

end ZhukCSP.Simplified

