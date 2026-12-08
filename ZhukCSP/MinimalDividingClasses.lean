import ZhukCSP.StrongFactorSteps
import Mathlib.Data.Fintype.BigOperators

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} {T : DividingType} {B C : Subalg X}

/-- The block of the same global congruence through a different parent
element is again a step of exactly the same type. -/
theorem parallel_factor_block {σ} (step : StepAt (.factor T) σ C B) (b : B.elts) :
    ∃ C', StepAt (.factor T) σ C' B ∧ ∀ a, a ∈ C'.elts ↔ a ∈ B.elts ∧ σ.r a b.val := by
  classical
  obtain ⟨small,F,kernel,ty,star,free,q,cls⟩ := step
  obtain ⟨c,hc⟩ := C.live
  obtain ⟨inB,atq⟩ := (Set.ext_iff.mp cls _).mp hc
  obtain ⟨_,d,hd,out⟩ := Set.ssubset_iff_exists.mp small
  have other : ∃ x ∈ B.elts, F.map x ≠ F.map b.val := by
    by_cases eqn : F.map c = F.map b.val
    · exact ⟨d,hd,fun e => out ((Set.ext_iff.mp cls _).mpr ⟨hd,e.trans (eqn.symm.trans atq)⟩)⟩
    · exact ⟨c,inB,eqn⟩
  have next := F.fibre_step B b ty star free other
  exact ⟨F.fibre B b,⟨next.1,F,kernel,ty,star,free,F.map b.val,rfl⟩,
    fun a => and_congr_right' (kernel a b.val).symm⟩

def DividesParent (T : DividingType) (B : Subalg X) (σ : Congruence (algebra X)) :=
  ∃ C, StepAt (.factor T) σ C B

/-- All elements indistinguishable from the chosen element by the global
dividing congruences of this type form a finite MT block. -/
theorem common_class (T : DividingType) (B : Subalg X) (b : B.elts) :
    ∃ C, MultiStep T C B ∧ ∀ a, a ∈ C.elts ↔ a ∈ B.elts ∧
      ∀ σ, DividesParent T B σ → σ.r a b.val := by
  classical
  let blocks : Set (Subalg X) := {U | Step (.factor T) U B ∧ b.val ∈ U.elts}
  let sets : Finset (Set X) := (Set.image Subalg.elts blocks).toFinset
  let n := sets.card
  let e : Fin n ≃ {s // s ∈ sets} := (Fintype.equivFinOfCardEq (by simp [n])).symm
  have chooseU (i : Fin n) : ∃ U ∈ blocks, U.elts = (e i).val :=
    (Set.mem_toFinset (s := Set.image Subalg.elts blocks)).mp (e i).property
  choose U hU he using chooseU
  let C : Subalg X := {
    elts := {x ∈ B.elts | ∀ i, x ∈ (U i).elts}
    live := ⟨b.val,b.property,fun i => (hU i).2⟩
    closed := fun s x hx => ⟨B.closed s _ (fun j => (hx j).1),fun i => (U i).closed s _ (fun j => (hx j).2 i)⟩ }
  refine ⟨C,⟨n,U,fun i => (hU i).1,fun _ => Iff.rfl⟩,fun a => ?_⟩
  constructor
  · rintro ⟨ha,h⟩; refine ⟨ha,fun σ ⟨D,st⟩ => ?_⟩
    obtain ⟨D',s,mem⟩ := parallel_factor_block st b
    have inBlocks : D' ∈ blocks := ⟨⟨σ,s⟩,(mem _).mpr ⟨b.property,σ.refl _⟩⟩
    let key : {s // s ∈ sets} := ⟨D'.elts,(Set.mem_toFinset (s := Set.image Subalg.elts blocks)).mpr ⟨D',inBlocks,rfl⟩⟩
    have eqn : (U (e.symm key)).elts = D'.elts := (he _).trans (congrArg Subtype.val (e.apply_symm_apply key))
    exact ((mem a).mp (eqn ▸ h (e.symm key))).2
  · rintro ⟨ha,h⟩; refine ⟨ha,fun i => ?_⟩
    obtain ⟨σ,step⟩ := (hU i).1
    obtain ⟨F,ker,_,_,_,q,cls⟩ := step.2
    have atb := ((Set.ext_iff.mp cls b.val).mp (hU i).2).2
    exact (Set.ext_iff.mp cls a).mpr ⟨ha,((ker a b.val).mp (h σ ⟨U i,step⟩)).trans atb⟩

/-- Inclusion-minimal MT subuniverses are the common-congruence classes
of their elements. This identifies the pins used in Lemma 31 and in 44. -/
theorem minimal_multi_iff_class (minimal : Minimal (fun U : Set X => ∃ C : Subalg X, C.elts = U ∧ MultiStep T C B) C.elts)
    {b} (hb : b ∈ C.elts) (a : X) : a ∈ C.elts ↔ a ∈ B.elts ∧ ∀ σ, DividesParent T B σ → σ.r a b := by
  obtain ⟨C',eqn,h⟩ := minimal.1
  have same : C' = C := Subalg.ext eqn
  subst C'
  obtain ⟨n,U,edges,mem⟩ := h
  obtain ⟨D,multi,cls⟩ := common_class T B ⟨b,((mem _).mp hb).1⟩
  have sub : D.elts ⊆ C.elts := by
    intro x hx
    obtain ⟨par,all⟩ := (cls _).mp hx
    apply (mem _).mpr; refine ⟨par,fun i => ?_⟩
    obtain ⟨σ,st⟩ := edges i
    obtain ⟨F,ker,_,_,_,q,block⟩ := st.2
    apply (Set.ext_iff.mp block x).mpr
    exact ⟨par,((ker x b).mp (all σ ⟨U i,st⟩)).trans (((Set.ext_iff.mp block _).mp (((mem _).mp hb).2 i)).2)⟩
  exact (Set.Subset.antisymm (minimal.2 ⟨D,rfl,multi⟩ sub) sub) ▸ cls a

end ZhukCSP.Simplified
