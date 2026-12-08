import ZhukCSP.MultiStrongBoxes

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m} [Nonempty X] {f : X → Y}

theorem no_s_step_of_sfree {Y : StrategyCarrier m} {B C : Subalg Y} (free : SFree B.alg)
    (edge : Step (.localStep .strong) C B) : False := by
  obtain ⟨_,proper,_,G,sub,hit,ba,cen⟩ := edge
  obtain ⟨_,b,bb,out⟩ := Set.ssubset_iff_exists.mp proper
  exact out (sub (Set.eq_univ_iff_forall.mp (free G hit ba cen) (⟨b,bb⟩ : B.alg)))

/-- A proper image of a dividing pin is saturated relative to its starting
parent. This allows different projected pins to use a common representative. -/
def FibreTransport (hom : X.Hom Y f) (T T' : DividingType) :=
  ∀ {B C : Subalg X} {σ}, Strong B (Subalg.full X) → SFree (B.image hom).alg → StepAt (.factor T) σ C B →
    C.image hom = B.image hom ∨ (Step (.factor T') (C.image hom) (B.image hom) ∧
      ∀ x ∈ B.elts, ∀ y ∈ C.elts, f x = f y → x ∈ C.elts)

theorem dividing_fibre_transport (hom : X.Hom Y f) (onto : Function.Surjective f) (T : DividingType) :
    FibreTransport hom T .dividing := by
  intro B C σ base free e
  rcases forward_dividing base hom onto e with same | s | ⟨step,ker⟩
  · exact Or.inl same
  · exact (no_s_step_of_sfree free s).elim
  obtain ⟨sub,F,det,_,_,_,q,cls⟩ := e
  refine Or.inr ⟨step,fun x bx y cy eqn => ?_⟩
  exact (Set.ext_iff.mp cls x).mpr ⟨bx,((det x y).mp (ker x bx y (sub.subset cy) eqn)).trans
    ((Set.ext_iff.mp cls y).mp cy).2⟩

/-- The finite intersection argument of 14(fm). A collapsed pin is absorbed
into the starting parent before the remaining pins are projected. -/
theorem finite_fibre_transport (hom : X.Hom Y f) {T T'} (transfer : FibreTransport hom T T')
    {I : Type} [DecidableEq I] (s : Finset I) {B C : Subalg X}
    (root : Strong B (Subalg.full X)) (free : SFree (B.image hom).alg)
    (U : I → Subalg X) (edges : ∀ i ∈ s, U i = B ∨ Step (.factor T) (U i) B)
    (mem : ∀ x, x ∈ C.elts ↔ x ∈ B.elts ∧ ∀ i ∈ s, x ∈ (U i).elts) :
    MultiStep T' (C.image hom) (B.image hom) := by
  classical
  induction s using Finset.strongInductionOn generalizing B U with
  | _ s ih =>
    obtain ⟨a,ca⟩ := C.live
    obtain ⟨ba,atU⟩ := (mem a).mp ca
    have inc (i) (hi : i ∈ s) : (U i).elts ⊆ B.elts :=
      (edges i hi).elim (fun e => e ▸ Set.Subset.rfl) (fun e => e.choose_spec.1.subset)
    by_cases collapsed : ∃ i ∈ s, (U i).image hom = B.image hom
    · obtain ⟨k,hk,eqn⟩ := collapsed
      have kroot : Strong (U k) (Subalg.full X) :=
        (edges k hk).elim (fun e => e.symm ▸ root) (fun e => .cons e root)
      let V (j : I) := if hj : j ∈ s then (U k).meet (U j) ⟨a,atU k hk,atU j hj⟩ else U k
      have vk (j) (hj : j ∈ s) : (V j).elts = (U k).elts ∩ (U j).elts := by simp only [V,dite_eq_left hj,Subalg.meet]
      have step (j) (hj : j ∈ s.erase k) : V j = U k ∨ Step (.factor T) (V j) (U k) := by
        have js := Finset.mem_of_mem_erase hj
        have epar : ∀ h, (U k).meet B h = U k := fun _ => Subalg.ext (Set.inter_eq_left.mpr (inc k hk))
        rcases edges j js with same | ⟨σ,st⟩
        · exact Or.inl (Subalg.ext ((vk j js).trans (Set.inter_eq_left.mpr (same.symm ▸ inc k hk))))
        · have res := strong_meet_step kroot root st ⟨a,atU k hk,atU j js⟩
          simp only [epar] at res
          simpa only [V,dite_eq_left js] using res.imp id (fun e => ⟨σ,e⟩)
      rw [← eqn]
      apply ih (s.erase k) (Finset.erase_ssubset hk) kroot (eqn.symm ▸ free) V step
      intro x; rw [mem]; constructor
      · rintro ⟨_,ok⟩
        exact ⟨ok k hk,fun j hj => (Set.ext_iff.mp (vk j (Finset.mem_of_mem_erase hj)) x).mpr
          ⟨ok k hk,ok j (Finset.mem_of_mem_erase hj)⟩⟩
      · rintro ⟨kx,ok⟩; refine ⟨inc k hk kx,fun j hj => ?_⟩
        by_cases e : j = k
        · exact e.symm ▸ kx
        · exact ((Set.ext_iff.mp (vk j hj) x).mp (ok j (Finset.mem_erase.mpr ⟨e,hj⟩))).2
    · have proper (i : s) : Step (.factor T') ((U i).image hom) (B.image hom) ∧
          ∀ x ∈ B.elts, ∀ y ∈ (U i).elts, f x = f y → x ∈ (U i).elts := by
        have diff := fun e => collapsed ⟨i,i.property,e⟩
        rcases edges i i.property with same | ⟨σ,st⟩
        · exact (diff (congrArg (fun b : Subalg X => b.image hom) same)).elim
        · exact (transfer root free st).resolve_left diff
      apply multi_of_weak_family (fun i : s => (U i).image hom) (fun i => Or.inr (proper i).1)
      intro z; constructor
      · rintro ⟨x,cx,rfl⟩; obtain ⟨bx,ok⟩ := (mem x).mp cx
        exact ⟨⟨x,bx,rfl⟩,fun i => ⟨x,ok i i.property,rfl⟩⟩
      · rintro ⟨⟨x,bx,rfl⟩,ok⟩
        refine ⟨x,(mem x).mpr ⟨bx,fun i hi => ?_⟩,rfl⟩
        obtain ⟨y,uy,eqn⟩ := ok ⟨i,hi⟩
        exact (proper ⟨i,hi⟩).2 x bx y uy eqn.symm

theorem multi_image_of_transport (hom : X.Hom Y f) {T T'} (transfer : FibreTransport hom T T')
    {B C : Subalg X} (root : Strong B (Subalg.full X)) (free : SFree (B.image hom).alg)
    (st : MultiStep T C B) : MultiStep T' (C.image hom) (B.image hom) := by
  obtain ⟨n,U,edge,mem⟩ := st
  apply finite_fibre_transport hom transfer Finset.univ root free U (fun i _ => Or.inr (edge i))
  simpa only [Finset.mem_univ,forall_const] using mem

/-- Lemma 14(fm) for D, including the untyped image of a family of PC or L pins. -/
theorem dividing_multi_image (hom : X.Hom Y f) (onto : Function.Surjective f)
    {B C : Subalg X} (root : Strong B (Subalg.full X)) (free : SFree (B.image hom).alg)
    {T} (st : MultiStep T C B) : MultiStep .dividing (C.image hom) (B.image hom) :=
  multi_image_of_transport hom (dividing_fibre_transport hom onto T) root free st

end ZhukCSP.Simplified

