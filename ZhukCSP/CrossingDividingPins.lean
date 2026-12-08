import ZhukCSP.RelativePCPinFamilies

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {B D U V : Subalg X}

/-- A first loss of intersection across two strict steps has the same
dividing type on both sides. The conclusion retags the original step,
including its original parent and its global congruence. -/
theorem crossing_dividing_type (b : Strong B (Subalg.full X)) (d : Strong D (Subalg.full X))
    {K t σ τ} (u : StepAt K σ U B) (v : StepAt (.factor t) τ V D)
    (left : (U.elts ∩ D.elts).Nonempty) (right : (B.elts ∩ V.elts).Nonempty)
    (miss : ¬ (U.elts ∩ V.elts).Nonempty) : StepAt (.factor t) σ U B := by
  classical
  obtain ⟨x,ux,dx⟩ := left; obtain ⟨y,by',vy⟩ := right
  let P := B.meet D ⟨x,u.1.subset ux,dx⟩
  have root : Strong P (Subalg.full X) := strong_meet_root b d _
  have px : x ∈ P.elts := ⟨u.1.subset ux,dx⟩
  have py : y ∈ P.elts := ⟨by',v.1.subset vy⟩
  let L := P.meet U ⟨x,px,ux⟩; let G := P.meet V ⟨y,py,vy⟩
  have l : StepAt K σ L P := strict_pin_trace root b (fun _ h => h.1) u _ ⟨y,py,fun z => miss ⟨_,z,vy⟩⟩
  have g : StepAt (.factor t) τ G P := strict_pin_trace root d (fun _ h => h.2) v _ ⟨x,px,fun z => miss ⟨_,ux,z⟩⟩
  have absent : ¬ (L.elts ∩ G.elts).Nonempty := fun ⟨z,lu,gv⟩ => miss ⟨z,lu.2,gv.2⟩
  obtain ⟨k,_,rfl,_⟩ := (disjoint_pin_types l g absent).resolve_left (by simp) |>.resolve_left (by simp)
  obtain ⟨strict,F,det,orig,stars,free,q,cls⟩ := u
  obtain ⟨_,H,tag,ty,_,_,_⟩ := v
  have ef : F.kernel = σ := (congruence_ext_rel det).symm
  have eh : H.kernel = τ := (congruence_ext_rel tag).symm
  have same : LinearEquality F.target ↔ LinearEquality H.target := by
    constructor
    · intro lin; by_contra nl
      have rig := H.rigid_of_nonlinear (H.irreducible_iff.mpr ty.1) nl
      have eqn := rigid_disjoint_factors root g l (fun ⟨z,gv,lu⟩ => absent ⟨z,lu,gv⟩) (eh ▸ rig)
      exact nl ((H.linear_iff_of_kernel F (eh.symm ▸ ef.symm ▸ eqn)).mpr lin)
    · intro lin; by_contra nl
      have rig := F.rigid_of_nonlinear (F.irreducible_iff.mpr orig.1) nl
      have eqn := rigid_disjoint_factors root l g absent (ef ▸ rig)
      exact nl ((F.linear_iff_of_kernel H (ef.symm ▸ eh.symm ▸ eqn)).mpr lin)
  exact ⟨strict,F,det,DividingType.transfer ty orig.1 same.symm,stars,free,q,cls⟩

end ZhukCSP.Simplified

