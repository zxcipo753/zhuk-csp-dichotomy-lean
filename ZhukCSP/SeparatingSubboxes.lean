import ZhukCSP.MinimalSeparatorPins
import ZhukCSP.LinearMaximalSeparators

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {B C D : Subalg X}

omit [Nonempty X] in
theorem specify_dividing_pin {t σ} (st : StepAt (.factor t) σ C B) :
    ∃ u, u ≠ .dividing ∧ (u = .linear → t ≠ .pc) ∧ StepAt (.factor u) σ C B := by
  cases t with
  | linear => exact ⟨.linear,by decide,fun _ => by decide,st⟩
  | pc => exact ⟨.pc,by decide,by decide,st⟩
  | dividing =>
    obtain ⟨proper,F,ker,ty,bd,free,q,cls⟩ := st
    rcases (dividing_classification F.target).mp ty with l | r
    · exact ⟨.linear,by decide,fun _ => by decide,proper,F,ker,l,bd,free,q,cls⟩
    · exact ⟨.pc,by decide,fun _ => by decide,proper,F,ker,r,bd,free,q,cls⟩

/-- Enlarge the child, keeping its original parent and its maximal separator.
A minimal family on the intersection with the saturated competitor either
consists of one original pin or consists entirely of linear pins. -/
theorem maximal_separator_subbox (F : Factor X) (br : Strong B (Subalg.full X))
    (dr : Strong D (Subalg.full X)) {t} (st : MultiStep t C B) (hit : (B.elts ∩ D.elts).Nonempty)
    (sep : MaximalSeparator C D F.kernel) :
    ∃ E : Subalg X, C.elts ⊆ E.elts ∧ MaximalSeparator E D F.kernel ∧
      (Step (.factor t) E B ∨ (MultiStep .linear E B ∧ t ≠ .pc)) := by
  classical
  obtain ⟨z,bz,dz⟩ := hit
  let _ : Nonempty F.target := ⟨F.map z⟩
  let S := D.saturate F
  have sr : Strong S (Subalg.full X) := strong_pull F.hom F.onto (forward_strong_root F.hom F.onto dr)
  let P := B.meet S ⟨z,bz,z,dz,rfl⟩
  have pr : Strong P (Subalg.full X) := strong_meet_root br sr _
  obtain ⟨n,U,edges,mem⟩ := st
  choose σ step using edges
  obtain ⟨c,cc⟩ := C.live
  have all := ((mem c).mp cc).2
  have absent : ¬ ∃ x ∈ P.elts, ∀ i, x ∈ (U i).elts := by
    rintro ⟨x,⟨bx,d,dd,dx⟩,ok⟩
    exact sep.1 x ((mem x).mpr ⟨bx,ok⟩) d dd dx.symm
  obtain ⟨J,jne,miss,del⟩ := minimal_missing_pins P U absent
  let _ : Nonempty J := jne.to_subtype
  let _ : Fintype J := Fintype.ofFinite J
  let E := Subalg.familyMeet (fun j : J => U j.val) ⟨c,fun j => all j.val⟩
  have ce : C.elts ⊆ E.elts := fun x hx j => ((mem x).mp hx).2 j.val
  let j : J := Classical.choice inferInstance
  have eb : E.elts ⊆ B.elts := fun x hx => (step j.val).1.subset (hx j)
  refine ⟨E,ce,⟨fun x ex d dd eqn => miss ⟨x,⟨eb ex,d,dd,eqn.symm⟩,ex⟩,
    fun τ le out => sep.2 τ le (fun x cx d dd => out x (ce cx) d dd)⟩,?_⟩
  rcases subsingleton_or_nontrivial J with small | many
  · have eqn : E = U j.val := Subalg.ext (Set.ext fun x => ⟨fun hx => hx j,
      fun hx k => (Subsingleton.elim j k) ▸ hx⟩)
    exact Or.inl (eqn.symm ▸ (show Step (.factor t) (U j.val) B from ⟨σ j.val,step j.val⟩))
  · let _ : Nontrivial J := many
    choose u spec allow typed using fun i : J => specify_dividing_pin (step i.val)
    have lin := minimal_separating_family_linear br pr (fun _ h => h.1) (fun i : J => U i.val)
      typed spec ⟨c,fun i => all i.val⟩ miss del
    refine Or.inr ⟨multi_of_weak_family (fun i : J => U i.val) (fun i => Or.inr ⟨σ i.val,lin i ▸ typed i⟩)
      (fun x => ⟨fun h => ⟨eb h,h⟩,And.right⟩),allow j (lin j)⟩

end ZhukCSP.Simplified
