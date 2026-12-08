import ZhukCSP.ClassLiftRestrictions

namespace ZhukCSP.Simplified

variable {Q X : StrategyCarrier m} [Nonempty Q] {R : Q → X → Prop}
    {K : Congruence (algebra X)} {B C E : Subalg X}

/-- Each simultaneous absorber and center of E meets the supported part of E. -/
def MeetsBoth (S : Set X) (E : Subalg X) :=
  ∀ G : Set X, BothIn G E → (E.elts ∩ G).Nonempty → (S ∩ (E.elts ∩ G)).Nonempty

theorem ClassLift.local_step (free : BACFree Q) (cl : Compatible (algebra Q) (algebra X) R)
    {t σ} (edge : StepAt (.localStep t) σ C E) (prev : ClassLift R K E.elts)
    (hit : (support R ∩ C.elts).Nonempty) (meet : MeetsBoth (support R) E) :
    ClassLift R K C.elts := by
  obtain ⟨le,_,block⟩ := edge
  obtain ⟨x,⟨q,r⟩,hx⟩ := hit
  have pin {U : Set X} (kind : BinaryAbsorbs (algebra E.alg) (Subtype.val ⁻¹' U) ∨
      Central (algebra E.alg) (Subtype.val ⁻¹' U)) (h : ∃ a y, y ∈ E.elts ∧ R a y ∧ y ∈ U)
      (sub : E.elts ∩ U ⊆ C.elts) := (prev.local_pin free cl kind h).mono sub
  cases t with
  | ba => exact pin (Or.inl block) ⟨q,x,le.subset hx,r,hx⟩ Set.inter_subset_right
  | central => exact pin (Or.inr block) ⟨q,x,le.subset hx,r,hx⟩ Set.inter_subset_right
  | strong =>
    obtain ⟨U,sub,⟨u,hu⟩,ba,cen⟩ := block
    let G : Set X := Subtype.val '' U
    have eqn : (Subtype.val ⁻¹' G : Set E.alg) = U :=
      Set.preimage_image_eq _ Subtype.val_injective
    have both : BothIn G E := ⟨eqn.symm ▸ ba,eqn.symm ▸ cen⟩
    obtain ⟨y,⟨a,ry⟩,ey,gy⟩ := meet G both ⟨u.val,u.property,u,hu,rfl⟩
    apply pin (Or.inl both.1) ⟨a,y,ey,ry,gy⟩
    rintro _ ⟨_,v,hv,rfl⟩; exact sub hv

/-- A free quotient retains every label along a strong history if a fixed label
is incident to every point of the starting parent. This is the suffix argument
in Lemma 77 and allows arbitrary additional dividing steps. -/
theorem anchored_projection (free : BACFree Q) (cl : Compatible (algebra Q) (algebra X) R)
    (hist : Strong C B) (anchor : ∃ a, ∀ x ∈ B.elts, R a x)
    (onto : ∀ q, ∃ x ∈ B.elts, R q x) : ∀ q, ∃ x ∈ C.elts, R q x := by
  obtain ⟨a,anc⟩ := anchor
  induction hist with
  | refl => exact onto
  | @cons C E B t edge earlier ih =>
    have full := ih onto anc
    have all (x) (hx : x ∈ E.elts) := anc x (earlier.subset hx)
    obtain ⟨σ,st⟩ := edge
    cases t with
    | localStep t =>
      let K := universalCongruence (algebra X)
      choose w ew rw using full
      have prev : ClassLift R K E.elts := ⟨w,fun i => ⟨ew i,rw i⟩,fun _ _ => trivial⟩
      obtain ⟨c,hc⟩ := C.live
      have meet : MeetsBoth (support R) E := fun _ _ ⟨x,hx,g⟩ => ⟨x,⟨a,all x hx⟩,hx,g⟩
      obtain ⟨v,hv,_⟩ := prev.local_step free cl st ⟨c,⟨a,all c (st.1.subset hc)⟩,hc⟩ meet
      exact fun i => ⟨v i,hv i⟩
    | factor t =>
      obtain ⟨_,F,_,_,_,ff,q,cls⟩ := st
      let H := (E.image F.hom).alg
      let _ : Nonempty H := (E.image F.hom).live.to_subtype
      let J (d : H) (i : Q) := ∃ x ∈ E.elts, F.map x = d.val ∧ R i x
      have column (d : H) : J d a := by
        obtain ⟨x,hx,ex⟩ := d.property; exact ⟨x,hx,ex,all x hx⟩
      have sd : Subdirect J := by
        refine ⟨fun d => ⟨a,column d⟩,?_⟩
        intro i; obtain ⟨x,hx,r⟩ := full i
        exact ⟨⟨_,x,hx,rfl⟩,x,hx,rfl,r⟩
      have comp : Compatible (algebra H) (algebra Q) J := by
        intro s d i h; choose x hx ex rx using h
        exact ⟨X.op x,E.closed s x hx,(F.hom s _).trans (congrArg F.target.op (funext ex)),cl s i x rx⟩
      obtain ⟨c,hc⟩ := C.live
      obtain ⟨ec,fc⟩ := (Set.ext_iff.mp cls c).mp hc
      intro i
      obtain ⟨x,hx,fx,rx⟩ := full_of_column ff.1 free comp sd ⟨a,column⟩ ⟨q,c,ec,fc⟩ i
      exact ⟨x,(Set.ext_iff.mp cls _).mpr ⟨hx,fx⟩,rx⟩

end ZhukCSP.Simplified

