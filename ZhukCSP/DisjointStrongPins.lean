import ZhukCSP.StrongMeetTheorem
import ZhukCSP.DividingIntersections
import ZhukCSP.CentralBoxes

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} {U Z P : Subalg X}

theorem strong_pin_meets_step {σ τ T} (s : StepAt (.localStep .strong) σ U P)
    (z : StepAt T τ Z P) : (U.elts ∩ Z.elts).Nonempty := by
  obtain ⟨_,_,V,le,⟨a,ha⟩,ba,cen⟩ := s
  let G : Set X := Subtype.val '' V
  have eqn : (Subtype.val ⁻¹' G : Set P.alg) = V := Set.preimage_image_eq _ Subtype.val_injective
  obtain ⟨b,bz,v,hv,rfl⟩ := step_meets_both ⟨τ,z⟩ (G := G) ⟨eqn.symm ▸ ba,eqn.symm ▸ cen⟩
    ⟨a.val,a.property,a,ha,rfl⟩
  exact ⟨v.val,le hv,bz⟩

theorem local_pin_meets_factor {σ τ t u} (a : StepAt (.localStep t) σ U P)
    (b : StepAt (.factor u) τ Z P) : (U.elts ∩ Z.elts).Nonempty := by
  obtain ⟨_,F,_,_,_,free,q,cls⟩ := b
  have eqn := (local_step_image F.hom ⟨σ,a⟩).resolve_right (no_local_step_of_free free)
  obtain ⟨z,hz⟩ := Z.live
  obtain ⟨pz,fz⟩ := (Set.ext_iff.mp cls z).mp hz
  obtain ⟨x,hx,fx⟩ := (congrArg Subalg.elts eqn).symm ▸
    (show F.map z ∈ (P.image F.hom).elts from ⟨z,pz,rfl⟩)
  exact ⟨x,hx,(Set.ext_iff.mp cls _).mpr ⟨a.1.subset hx,fx.trans fz⟩⟩

theorem binary_pin_meets_center {σ τ} (a : StepAt (.localStep .ba) σ U P)
    (b : StepAt (.localStep .central) τ Z P) : (U.elts ∩ Z.elts).Nonempty := by
  obtain ⟨x,hx⟩ := U.live; obtain ⟨y,hy⟩ := Z.live
  obtain ⟨z,zu,zz⟩ := binary_meets_central (M := algebra P.alg) (fun _ => P.alg.special.1.2.1)
    a.2.2 b.2.2 ⟨⟨x,a.1.subset hx⟩,hx⟩ ⟨⟨y,b.1.subset hy⟩,hy⟩
  exact ⟨z.val,zu,zz⟩

/-- The three possible pairs of disjoint pins in Lemma 89. Dividing
congruences of either subtype are included in its D case. -/
def PinAlternatives (T V : StrongType) : Prop :=
  (T = .localStep .ba ∧ V = .localStep .ba) ∨
  (T = .localStep .central ∧ V = .localStep .central) ∨
  ∃ t u, T = .factor t ∧ V = .factor u

theorem disjoint_pin_types {σ τ T V} (a : StepAt T σ U P) (b : StepAt V τ Z P)
    (dis : ¬ (U.elts ∩ Z.elts).Nonempty) : PinAlternatives T V := by
  have rev : ¬ (Z.elts ∩ U.elts).Nonempty := fun h => dis (Set.inter_comm Z.elts U.elts ▸ h)
  cases T with
  | factor t =>
    cases V with
    | factor u => exact Or.inr (Or.inr ⟨t,u,rfl,rfl⟩)
    | localStep u => exact (rev (local_pin_meets_factor b a)).elim
  | localStep t =>
    cases V with
    | factor u => exact (dis (local_pin_meets_factor a b)).elim
    | localStep v =>
      cases t with
      | strong => exact (dis (strong_pin_meets_step a b)).elim
      | ba =>
        cases v with
        | ba => exact Or.inl ⟨rfl,rfl⟩
        | central => exact (dis (binary_pin_meets_center a b)).elim
        | strong => exact (rev (strong_pin_meets_step b a)).elim
      | central =>
        cases v with
        | ba => exact (rev (binary_pin_meets_center b a)).elim
        | central => exact Or.inr (Or.inl ⟨rfl,rfl⟩)
        | strong => exact (rev (strong_pin_meets_step b a)).elim

theorem factor_pin_stable {σ t} (a : StepAt (.factor t) σ U P) {x y : X}
    (px : x ∈ P.elts) (uy : y ∈ U.elts) (xy : σ.r x y) : x ∈ U.elts := by
  obtain ⟨_,F,ker,_,_,_,q,cls⟩ := a
  exact (Set.ext_iff.mp cls x).mpr ⟨px,((ker _ _).mp xy).trans ((Set.ext_iff.mp cls y).mp uy).2⟩

variable [Nonempty X]

theorem disjoint_factor_containment {σ τ t u} (p : TaggedHistory (Subalg.full X) P)
    (a : StepAt (.factor t) σ U P) (b : StepAt (.factor u) τ Z P)
    (dis : ¬ (U.elts ∩ Z.elts).Nonempty) : ∀ x y, p.kernel.r x y → τ.r x y → σ.r x y := by
  obtain ⟨z,hz⟩ := Z.live
  rcases dividing_mixed_intersection p (p.next b) ⟨z,b.1.subset hz,hz⟩ a with h | all
  · exact fun x y k r => h.1 x y k ⟨k,r⟩
  obtain ⟨a',ha⟩ := U.live
  obtain ⟨w,⟨wz,wp⟩,wa⟩ := all a' (a.1.subset ha)
  exact (dis ⟨w,factor_pin_stable a wp ha wa,wz⟩).elim

/-- The two pulled-back kernels agree on the parent history congruence.
There is a genuine off-kernel pair in that congruence. -/
theorem disjoint_factor_agreement {σ τ t u} (p : TaggedHistory (Subalg.full X) P)
    (a : StepAt (.factor t) σ U P) (b : StepAt (.factor u) τ Z P)
    (dis : ¬ (U.elts ∩ Z.elts).Nonempty) :
    (∀ x y, p.kernel.r x y → (σ.r x y ↔ τ.r x y)) ∧ ∃ x y, p.kernel.r x y ∧ ¬ σ.r x y := by
  have rev : ¬ (Z.elts ∩ U.elts).Nonempty := fun h => dis (Set.inter_comm Z.elts U.elts ▸ h)
  obtain ⟨x,hx⟩ := U.live; obtain ⟨y,hy⟩ := Z.live
  exact ⟨fun x y k => ⟨disjoint_factor_containment p b a rev x y k,disjoint_factor_containment p a b dis x y k⟩,
    x,y,p.fixed x y (a.1.subset hx) (b.1.subset hy),fun xy =>
      dis ⟨y,factor_pin_stable a (b.1.subset hy) hx (σ.symm xy),hy⟩⟩

end ZhukCSP.Simplified

