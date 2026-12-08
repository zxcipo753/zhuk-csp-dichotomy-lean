import ZhukCSP.SaturatedPinTraces

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {B C : Subalg X}

noncomputable abbrev Subalg.saturatedBy (B : Subalg X) (θ : Congruence (algebra X)) :=
  B.saturate (factorOfCongruence X θ)

omit [Nonempty X] in
theorem mem_saturatedBy (B : Subalg X) (θ : Congruence (algebra X)) (x : X) :
    x ∈ (B.saturatedBy θ).elts ↔ ∃ y ∈ B.elts, θ.r x y :=
  ⟨fun ⟨y,by',eqn⟩ => ⟨y,by',Quotient.exact eqn.symm⟩,fun ⟨y,by',r⟩ => ⟨y,by',Quotient.sound (θ.symm r)⟩⟩

omit [Nonempty X] in
theorem subset_saturatedBy (B : Subalg X) (θ : Congruence (algebra X)) :
    B.elts ⊆ (B.saturatedBy θ).elts := fun x hx => (mem_saturatedBy ..).mpr ⟨x,hx,θ.refl _⟩

/-- Saturation by all history tags through the selected pin yields a
single class. Restoring the original parent cuts out exactly the original pin. -/
theorem history_fibre_data (p : TaggedHistory (Subalg.full X) B) {t σ} (st : StepAt (.factor t) σ C B) :
    let θ := (p.next st).kernel
    let P := B.saturatedBy θ
    let U := C.saturatedBy θ
    Strong P (Subalg.full X) ∧ Step (.factor t) U P ∧ (∀ x ∈ U.elts, ∀ y ∈ U.elts, θ.r x y) ∧
      ∀ x ∈ U.elts, x ∈ B.elts → x ∈ C.elts := by
  intro θ P U
  let F := factorOfCongruence X θ
  let _ : Nonempty F.target := ⟨F.map (Classical.choice (inferInstance : Nonempty X))⟩
  have par := strong_pull F.hom F.onto (forward_strong_root F.hom F.onto p.strong)
  have st' := factor_saturate_strict F st (fun x y r => ((factor_kernel_iff θ x y).mp r).2)
  refine ⟨par,st',?_,?_⟩
  · intro x hx y hy
    obtain ⟨a,ca,xa⟩ := (mem_saturatedBy C θ x).mp hx
    obtain ⟨b,cb,yb⟩ := (mem_saturatedBy C θ y).mp hy
    exact θ.trans xa (θ.trans ((p.next st).fixed a b ca cb) (θ.symm yb))
  · intro x hx bx
    obtain ⟨a,ca,xa⟩ := (mem_saturatedBy C θ x).mp hx
    exact factor_pin_stable st bx ca xa.2

/-- Remove the two history saturations from actual rows. The two one-sided
boxes are occupied before either saturation. -/
theorem restore_two_history_fibres {W Y : StrategyCarrier m} [Nonempty W] [Nonempty Y]
    {f : W → X} {g : W → Y} (hf : W.Hom X f) (hg : W.Hom Y g)
    (sf : Function.Surjective f) (sg : Function.Surjective g)
    {P Q : Subalg Y} (p : TaggedHistory (Subalg.full X) B) (r : TaggedHistory (Subalg.full Y) P)
    {t u σ τ} (s : StepAt (.factor t) σ C B) (d : StepAt (.factor u) τ Q P)
    (left : ∃ w, f w ∈ C.elts ∧ g w ∈ P.elts) (right : ∃ w, f w ∈ B.elts ∧ g w ∈ Q.elts)
    (sat : ∃ w, f w ∈ (C.saturatedBy (p.next s).kernel).elts ∧ g w ∈ (Q.saturatedBy (r.next d).kernel).elts) :
    ∃ w, f w ∈ C.elts ∧ g w ∈ Q.elts := by
  let θ := (p.next s).kernel; let φ := (r.next d).kernel
  obtain ⟨bp,⟨σ',s'⟩,fixedS,restoreS⟩ := history_fibre_data p s
  obtain ⟨dp,⟨τ',d'⟩,fixedD,restoreD⟩ := history_fibre_data r d
  let U := (C.saturatedBy θ).preimage hf sf; let V := (Q.saturatedBy φ).preimage hg sg
  have us := stepAt_pull hf sf s'; have vs := stepAt_pull hg sg d'
  have br := strong_pull hf sf bp; have dr := strong_pull hg sg dp
  have ur : Strong U (Subalg.full W) := .cons ⟨_,us⟩ br
  have vr : Strong V (Subalg.full W) := .cons ⟨_,vs⟩ dr
  obtain ⟨a,ca,pa⟩ := left; obtain ⟨b,bb,qb⟩ := right
  obtain ⟨x,vx,ux,bx⟩ := restore_fixed_pin_history hf sf vr br us p
    (fun _ h _ k => (fixedS _ h _ k).1) sat ⟨a,subset_saturatedBy C θ ca,s.1.subset ca⟩
    ⟨b,subset_saturatedBy Q φ qb,subset_saturatedBy B θ bb,bb⟩
  let L := U.meet (B.preimage hf sf) ⟨a,subset_saturatedBy C θ ca,s.1.subset ca⟩
  have lr : Strong L (Subalg.full W) := strong_meet_root ur (strong_pull hf sf p.strong) _
  obtain ⟨z,lz,vz,pz⟩ := restore_fixed_pin_history hg sg lr dr vs r
    (fun _ h _ k => (fixedD _ h _ k).1) ⟨x,vx,ux,bx⟩
    ⟨b,subset_saturatedBy Q φ qb,d.1.subset qb⟩
    ⟨a,⟨subset_saturatedBy C θ ca,s.1.subset ca⟩,subset_saturatedBy P φ pa,pa⟩
  exact ⟨z,restoreS _ lz.1 lz.2,restoreD _ vz pz⟩

end ZhukCSP.Simplified

