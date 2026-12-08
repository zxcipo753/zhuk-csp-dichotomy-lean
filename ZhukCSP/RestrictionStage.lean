import ZhukCSP.RestrictionPolicy
import ZhukCSP.Theorem43

namespace ZhukCSP.Algorithm

open Search Simplified

variable {qs : Input n d} {D : State n d} {c : Move n d} {w : Fin n → Op (Fin d) (k+2)}

def cutStage {kind} (h : CutPremises qs D c w kind) : StrategyStage (Fin n) (Fin d) k where
  domains := D
  op v x := ⟨w v (fun j => (x j).val),h.closed v _ (fun j => (x j).property)⟩
  special v := special_wnu_subOp (h.special v)
    (show IsSubuniverse (singleAlg (w v)) {a | (v,a) ∈ D} from fun _ x hx => h.closed v x hx)

def fibreRead (v : Fin n) : DomainAt D v ≃ ↥(fibre D v) where
  toFun a := ⟨a.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.property⟩⟩
  invFun a := ⟨a.val,(Finset.mem_filter.mp a.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cutStage_rows {kind} (h : CutPremises qs D c w kind) (r) :
    (listNetwork qs r).CompatibleOn D (cutStage h).op :=
  fun x hx => h.tables _ (qs.get_mem r) (fun j i => (x j i).val) hx

theorem cut_fibre_bounds {kind} (h : CutPremises qs D c w kind) :
    ({a : DomainAt D c.var | a.val ∈ c.keep} : Set _).Nonempty ∧
    {a : DomainAt D c.var | a.val ∈ c.keep} ⊂ Set.univ := by
  obtain ⟨x,hx⟩ := h.proper.1
  obtain ⟨b,hb,out⟩ := Finset.exists_of_ssubset h.proper.2
  exact ⟨⟨⟨x,(Finset.mem_filter.mp (h.proper.2.subset hx)).2⟩,hx⟩,
    Set.ssubset_iff_exists.mpr ⟨Set.subset_univ _,⟨b,(Finset.mem_filter.mp hb).2⟩,trivial,out⟩⟩

/-- A root pin on the actual current domain gives exactly the list driver's positive branch. -/
theorem cut_side_of_step {kind} (h : CutPremises qs D c w kind)
    (build : ∀ [Nonempty (domainAlg (cutStage h).special c.var).carrier], ∃ C : Subalg (domainAlg (cutStage h).special c.var),
      (∀ a ∈ C.elts, a.val ∈ c.keep) ∧ ∃ t : StrongType, (t = .localStep .ba ∨ t = .localStep .central ∨ t = .factor .pc) ∧
      Simplified.Step t C (Subalg.full _)) (sat : Sat qs D) : Sat qs (side D c true) := by
  obtain ⟨s,hs⟩ := sat
  let _ (v : Fin n) : Nonempty (DomainAt D v) := ⟨⟨s v,hs.1 v⟩⟩
  let _ (v : Fin n) : Nonempty (DomainAt (cutStage h).domains v) := ⟨⟨s v,hs.1 v⟩⟩
  let _ : Nonempty (domainAlg (cutStage h).special c.var).carrier := ⟨⟨s _,hs.1 _⟩⟩
  obtain ⟨C,keep,t,ty,step⟩ := build
  obtain ⟨x,sol,hx⟩ := (zhuk_43 (S := cutStage h) (cutStage_rows h) h.cycle h.irreducible c.var C ty step).mp
    ⟨fun v => ⟨s v,hs.1 v⟩,hs.2⟩
  exact ⟨x.values,(side_solution_iff ..).mpr ⟨⟨fun v => (x v).property,sol⟩,decide_eq_true (keep _ hx)⟩⟩

theorem local_cut_side {kind} (h : CutPremises qs D c w kind) (t : LocalType) (ok : t=.ba ∨ t=.central)
    (localBlock : t.block (domainAlg (cutStage h).special c.var) {a | a.val ∈ c.keep}) :
    Sat qs D → Sat qs (side D c true) := by
  apply cut_side_of_step h
  intro inst
  let X := domainAlg (cutStage h).special c.var
  let _ : Nonempty X := inst
  let U : Set X := {a | a.val ∈ c.keep}
  have closed : IsSubuniverse (algebra X) U := by
    rcases ok with rfl | rfl
    · exact localBlock.2.2.1
    · exact localBlock.absorbs.choose_spec.2.2.1
  let C : Subalg X := ⟨U,(cut_fibre_bounds h).1,closed⟩
  have hom : (Subalg.full X).alg.Hom X Subtype.val := fun _ _ => rfl
  have sur : Function.Surjective (Subtype.val : (Subalg.full X).alg → X) := fun a => ⟨⟨a,trivial⟩,rfl⟩
  exact ⟨C,fun _ ha => ha,.localStep t,ok.imp (congrArg _) (fun e => Or.inl (congrArg _ e)),
    universalCongruence _,(cut_fibre_bounds h).2,fun _ _ => trivial,t.pull hom sur localBlock⟩

theorem binary_cut_side (h : CutPremises qs D c w .binary) : Sat qs D → Sat qs (side D c true) := by
  obtain ⟨cl,g⟩ := h.genuine
  exact local_cut_side h .ba (Or.inl rfl)
    (preimage_absorbs (show AlgHom (singleAlg ((cutStage h).op c.var)) (singleAlg (subOp cl))
      (fibreRead c.var) from fun _ _ => rfl) g)

theorem central_cut_side (h : CutPremises qs D c w .central) : Sat qs D → Sat qs (side D c true) := by
  obtain ⟨cl,g⟩ := h.genuine
  exact local_cut_side h .central (Or.inr rfl)
    (Simplified.central_preimage (show AlgHom (singleAlg ((cutStage h).op c.var)) (singleAlg (subOp cl))
      (fibreRead c.var) from fun _ _ => rfl) g)

end ZhukCSP.Algorithm
