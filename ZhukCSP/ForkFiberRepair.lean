import ZhukCSP.ThreeRowShift

namespace ZhukCSP.StrategyCarrier

/-- The induction statement is uniform in the intermediate row algebra.
Its index counts only steps strictly before the two affine pins. -/
def Descent (m N : Nat) := ∀ {A B : StrategyCarrier m} {s t : Nat}, s+t = N →
  ∀ (S : Span A B) (F : AffineFlag A s) (G : AffineFlag B t),
    S.Meets F.before G.before → S.Corners F.chosen G.chosen → S.Meets F.chosen G.chosen

namespace Span

variable {A B P : StrategyCarrier m} (S : Span A B) {j : P → S.fork}

theorem pulled_cross_closed (hj : Hom P S.fork j) :
    Compatible (singleAlg P.op) (singleAlg P.op) (fun p q => S.cross (j p) (j q)) := by
  intro s x y h
  rw [hj,hj]; exact S.cross_closed s _ _ h

theorem affine_repair (ih : Descent m n) (hj : Admissible j) (H : AffineFlag P n)
    {U : Set A} (lin : SumFiber A.op U) {p q : P} (hp : p ∈ H.chosen)
    (hq : S.li (j q) ∈ U) (bridge : S.cross (j q) (j p)) :
    ∃ x y : P, x ∈ H.chosen ∧ S.li (j y) ∈ U ∧ S.cross (j x) (j y) := by
  let R (x y : P) := S.cross (j x) (j y)
  have cl := S.pulled_cross_closed hj.hom
  have sd : Subdirect R := ⟨fun x => ⟨x,S.cross_refl _⟩,fun y => ⟨y,S.cross_refl _⟩⟩
  let T := ofRelation R cl sd
  let G := AffineFlag.terminal P (lin.preimage (hom_comp S.li_good.hom hj.hom))
  have gq : q ∈ G.chosen := ⟨q,hq,rfl⟩
  obtain ⟨z,l,r,_,_⟩ := T.fork_of_three (a := p) (b := q)
    (ofRelation_edge.mpr (S.cross_refl (j p))) (ofRelation_edge.mpr bridge)
    (ofRelation_edge.mpr (S.cross_refl (j q)))
  obtain ⟨row,hx,hy⟩ := ih (Nat.add_zero n) T H G
    ⟨⟨(p,p),S.cross_refl _⟩,H.chosen_before hp,p,rfl⟩
    ⟨z,l ▸ hp,r ▸ gq⟩
  obtain ⟨y,hy,e⟩ := hy
  change y = row.val.2 at e
  exact ⟨row.val.1,row.val.2,hx,e ▸ hy,row.property⟩

/-- A nonlinear block that meets the penultimate carrier meets its
inhabited affine pin. This is applied to the inner coordinate only. -/
theorem nonlinear_repair {K : StrategyKind (m+2)} (nk : K ≠ .linear)
    (hj : Admissible j) (H : AffineFlag P n) {U : Set A} (typed : Block K A U)
    {p : P} (hp : p ∈ H.chosen) (seed : ∃ x ∈ H.before, S.li (j x) ∈ U) :
    ∃ x ∈ H.chosen, S.li (j x) ∈ U := by
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := seed
  obtain ⟨q,hq,_⟩ := hp
  let f := S.li ∘ j ∘ H.inc
  have good : Admissible f := .comp S.li_good (.comp hj H.steps.good)
  obtain ⟨blk,_⟩ := good.restrict typed ⟨t,ht⟩
  have kind : AbsorberOrCenter H.tip.op (f ⁻¹' U) ∨ PCSubuniverse H.tip.op (f ⁻¹' U) := by
    cases K with
    | binary t => exact .inl (.inl ⟨by decide,blk.subset,blk.closed,blk.ambient,t,blk.absorbs⟩)
    | central => exact .inl (.inr blk)
    | pc => exact .inr blk
    | linear => exact (nk rfl).elim
  obtain ⟨x,hx,px⟩ := nonlinear_meets_sumFiber H.tip.special kind ⟨t,ht⟩ H.affine ⟨q,hq⟩
  exact ⟨H.inc x,⟨x,px,rfl⟩,hx⟩

end Span
end ZhukCSP.StrategyCarrier
