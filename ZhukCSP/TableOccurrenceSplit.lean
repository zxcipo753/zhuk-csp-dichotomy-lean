import ZhukCSP.SplitOccurrenceTheorem
import ZhukCSP.CoverPrimeRestriction
import ZhukCSP.LocalTreeHistories
import ZhukCSP.MinimalProjections

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Nonempty V] [Fintype A] {D : Domains V A}
    {net : J → Table V A} {w : ∀ v, Op (DomainAt D v) (m+2)}
    (hw : ∀ v, SpecialWNU (w v)) (cl : ∀ r, (net r).CompatibleOn D w)
    (r : J) (i : Fin (net r).arity)

def splitStarRows (θ : Congruence (singleAlg (w ((net r).scope i)))) :
    Set (DomainAssignment D × DomainAt D ((net r).scope i)) :=
  {j | (∀ k, k ≠ r → (net k).Satisfied j.1.values) ∧
    (net r).splitRow D i j.2 ((net r).tailOf i j.1) ∧ congruenceStar θ (j.1 ((net r).scope i)) j.2}

include cl in
omit [Fintype V] [Nonempty V] [Fintype A] in
theorem splitStarRows_closed (θ : Congruence (singleAlg (w ((net r).scope i)))) (irr : IrreducibleCongruence θ) :
    IsSubuniverse (singleAlg (prodOp (piOp w) (w ((net r).scope i)))) (splitStarRows r i θ) := by
  intro s a h
  exact ⟨table_external_closed cl r s _ (fun j => (h j).1),
    (net r).compatible_splitRow i (cl r) s _ _ (fun j => (h j).2.1),
    (star_strict irr).closed s _ _ (fun j => (h j).2.2)⟩

/-- The actual finite algebra of star-relaxed assignments, with all other
constraints imposed and only the selected occurrence detached. -/
noncomputable abbrev tableOccurrenceSplit (one : OneConsistent net D) (sd : SolutionsSubdirect net D)
    (rect : RectangularAt ((net r).splitRow D i))
    (irr : IrreducibleCongruence (rectangularCongruence ((net r).compatible_splitRow i (cl r))
      (splitRow_left_total one r i) rect)) :
    let θ := rectangularCongruence ((net r).compatible_splitRow i (cl r)) (splitRow_left_total one r i) rect
    OccurrenceSplit (domainAlg hw) ((net r).scope i) (factorOfCongruence _ θ) := by
  intro θ
  let u := (net r).scope i
  let X : StrategyCarrier m := ⟨DomainAssignment D,Fintype.ofFinite _,piOp w,special_wnu_pi hw⟩
  let W := (X.prod (domainAlg hw u)).sub _ (splitStarRows_closed cl r i θ irr)
  let O := X.sub _ (tableSolutions_closed cl)
  let emb (o : O) : W := ⟨(o.val,o.val u),fun k _ => o.property k,
    ((net r).splitRow_iff i o.val).mpr (o.property r),(star_strict irr).contains _ _ (θ.refl _)⟩
  refine { world := W, original := O, coord := fun v j => j.val.1 v, coordHom := fun _ _ _ => rfl,
           spare := fun j => j.val.2, spareHom := fun _ _ => rfl, embed := emb, embedHom := fun _ _ => rfl,
           onto := ?_, diagonal := fun _ => rfl, restore := ?_, star := ?_ }
  · intro v d
    obtain ⟨s,hs,e⟩ := sd v d.val d.property
    exact ⟨⟨fun k => ⟨s k,hs.1 k⟩,hs.2⟩,Subtype.ext e⟩
  · rintro ⟨⟨x,b⟩,others,row,_⟩ eqn
    have h : θ.r (x u) b := Quotient.exact eqn
    obtain ⟨tail,atX,atB⟩ := h
    have sr := ((net r).splitRow_iff i x).mp (rect atX atB row)
    exact ⟨⟨x,fun k => (eq_or_ne k r).elim (fun e => e ▸ sr) (others k)⟩,fun _ => rfl⟩
  · intro j
    have ker : (factorOfCongruence (domainAlg hw u) θ).kernel = θ := congruence_ext_rel (factor_kernel_iff (X := domainAlg hw u) θ)
    exact ker.symm ▸ j.property.2.2

omit [Fintype V] [Nonempty V] in
/-- A witness for all proper compatible weakenings supplies the new value of
the split occurrence on the unrestricted domain. -/
theorem splitStarRows_of_weakening (one : OneConsistent net D) (rect : RectangularAt ((net r).splitRow D i))
    (irr : IrreducibleCongruence (rectangularCongruence ((net r).compatible_splitRow i (cl r))
      (splitRow_left_total one r i) rect)) (x : DomainAssignment D)
    (other : ∀ j, j ≠ r → (net j).Satisfied x.values) (all : ((net r).cover w).Satisfied x.values) :
    ∃ b, (x,b) ∈ splitStarRows r i (rectangularCongruence ((net r).compatible_splitRow i (cl r))
      (splitRow_left_total one r i) rect) := by
  obtain ⟨cw,sub,strict⟩ := rectangular_star_weakening _ _ _ irr
  obtain ⟨b,star,row⟩ := cover_implies_split i (((net r).mem_onScope _ ((net r).view x)).mp all) cw sub strict
  exact ⟨b,other,row,star⟩

end ZhukCSP.Simplified
