import ZhukCSP.LocalStrongTraces
import ZhukCSP.TreeReductionSteps

namespace ZhukCSP.Simplified

variable {X Z : StrategyCarrier m} {I : Type} {Y : I → StrategyCarrier m}
    {f : ∀ i, X → Y i}

def Subalg.box (P : Subalg X) (B : ∀ i, Subalg (Y i)) (hom : ∀ i, X.Hom (Y i) (f i))
    (live : ∃ x ∈ P.elts, ∀ i, f i x ∈ (B i).elts) : Subalg X where
  elts := {x ∈ P.elts | ∀ i, f i x ∈ (B i).elts}
  live := live
  closed := by
    intro s x h
    refine ⟨P.closed s _ (fun j => (h j).1),fun i => ?_⟩
    rw [hom i s]; exact (B i).closed s _ (fun j => (h j).2 i)

/-- The intersection and projection clauses 18(b,b1) for arbitrarily
interleaved BA and central histories. The absorbing terms may differ across
coordinates and stages. A nonempty final box supplies all intermediate witnesses. -/
theorem local_box_chain [Fintype I] (P : Subalg X) {C B : ∀ i, Subalg (Y i)}
    (hom : ∀ i, X.Hom (Y i) (f i)) (chain : ∀ i, AbsorptionChain (C i) (B i))
    (live : ∃ x ∈ P.elts, ∀ i, f i x ∈ (C i).elts) :
    ∃ old, AbsorptionChain (P.box C hom live) (P.box B hom old) := by
  classical
  obtain ⟨b,hp,hb⟩ := live
  have incl i := (chain i).strong.subset
  have old : ∃ x ∈ P.elts, ∀ i, f i x ∈ (B i).elts := ⟨b,hp,fun i => incl i (hb i)⟩
  let base := P.box B hom old
  let W (F : Finset I) : Subalg X := {
    elts := {x ∈ base.elts | ∀ j ∈ F, f j x ∈ (C j).elts}
    live := ⟨b,⟨hp,fun i => incl i (hb i)⟩,fun j _ => hb j⟩
    closed := by
      intro s x hx; refine ⟨base.closed s _ (fun k => (hx k).1),fun j hj => ?_⟩
      rw [hom j s]; exact (C j).closed s _ (fun k => (hx k).2 j hj) }
  have go (F : Finset I) : AbsorptionChain (W F) base := by
    induction F using Finset.induction_on with
    | empty =>
      have same : W ∅ = base := Subalg.ext (by ext x; simp [W])
      exact same ▸ AbsorptionChain.refl base
    | insert i F _ prev =>
      have memB : b ∈ (W F).elts := ⟨⟨hp,fun j => incl j (hb j)⟩,fun j _ => hb j⟩
      obtain ⟨parent,edge⟩ := absorption_trace (W F) (hom i) (chain i) ⟨b,memB,hb i⟩
      have eqRight : (W F).trace (B i) (hom i) parent = W F := by
        apply Subalg.ext; ext x; exact ⟨And.left,fun h => ⟨h,h.1.2 i⟩⟩
      have eqLeft : (W F).trace (C i) (hom i) ⟨b,memB,hb i⟩ = W (insert i F) := by
        apply Subalg.ext; ext x
        change ((_ ∧ ∀ j ∈ F, _) ∧ _) ↔ _ ∧ ∀ j ∈ insert i F, _
        rw [Finset.forall_mem_insert]; tauto
      rw [eqLeft,eqRight] at edge; exact edge.trans prev
  have finish : W Finset.univ = P.box C hom ⟨b,hp,hb⟩ := by
    apply Subalg.ext; ext x
    exact ⟨fun h => ⟨h.1.1,fun i => h.2 i (Finset.mem_univ _)⟩,
      fun h => ⟨⟨h.1,fun i => incl i (h.2 i)⟩,fun i _ => h.2 i⟩⟩
  exact ⟨old,finish ▸ go Finset.univ⟩

theorem local_box_image [Fintype I] (P : Subalg X) {C B : ∀ i, Subalg (Y i)}
    (hom : ∀ i, X.Hom (Y i) (f i)) (chain : ∀ i, AbsorptionChain (C i) (B i))
    (live : ∃ x ∈ P.elts, ∀ i, f i x ∈ (C i).elts) {g : X → Z} (hg : X.Hom Z g) :
    ∃ old, AbsorptionChain ((P.box C hom live).image hg) ((P.box B hom old).image hg) := by
  obtain ⟨old,edge⟩ := local_box_chain P hom chain live
  exact ⟨old,edge.map hg⟩

end ZhukCSP.Simplified
