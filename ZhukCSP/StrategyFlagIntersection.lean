import ZhukCSP.StrategyTowers
import Mathlib.Tactic.FinCases

namespace ZhukCSP

theorem SumFiber.inter {w : Op A m} {U V : Set A} (u : SumFiber w U) (v : SumFiber w V) :
    SumFiber w (U ∩ V) := by
  let C : Bool → Set A := fun b => if b then V else U
  have t (b) : SumFiber w (C b) := by cases b with | false => exact u | true => exact v
  have eqn : U ∩ V = {x | ∀ b, x ∈ C b} := Set.ext fun _ =>
    ⟨fun h b => by cases b with | false => exact h.1 | true => exact h.2,fun h => ⟨h false,h true⟩⟩
  exact eqn ▸ SumFiber.inter_family t

namespace StrategyCarrier.AffineFlag

variable {A B X : StrategyCarrier m}

/-- Concatenate the two pulled-back towers, and take the intersection of
their final sum labels only after both penultimate carriers have been reached. -/
theorem meet (F : AffineFlag X n) (G : AffineFlag X k) (ne : (F.before ∩ G.before).Nonempty) :
    ∃ H : AffineFlag X (k+n), H.before = F.before ∩ G.before ∧ H.chosen = F.chosen ∩ G.chosen := by
  obtain ⟨_,⟨a,rfl⟩,b,eb⟩ := ne
  obtain ⟨P,j,g,steps,good,comm,lift⟩ := G.steps.pull F.steps.good ⟨a,b,eb.symm⟩
  let H : AffineFlag X (k+n) := ⟨P,F.inc ∘ j,F.steps.append steps,
    (j ⁻¹' F.pin) ∩ (g ⁻¹' G.pin),(F.affine.preimage steps.good.hom).inter (G.affine.preimage good.hom)⟩
  refine ⟨H,Set.ext (fun x => ?_),Set.ext (fun x => ?_)⟩
  · constructor
    · rintro ⟨p,rfl⟩; exact ⟨⟨j p,rfl⟩,⟨g p,(comm p).symm⟩⟩
    · rintro ⟨⟨c,rfl⟩,d,e⟩
      obtain ⟨p,pc,_⟩ := lift c d e.symm
      exact ⟨p,congrArg F.inc pc⟩
  · constructor
    · rintro ⟨p,⟨hc,hd⟩,rfl⟩; exact ⟨⟨j p,hc,rfl⟩,⟨g p,hd,(comm p).symm⟩⟩
    · rintro ⟨⟨c,hc,rfl⟩,d,hd,e⟩
      obtain ⟨p,pc,pd⟩ := lift c d e.symm
      exact ⟨p,⟨(congrArg (· ∈ F.pin) pc).mpr hc,(congrArg (· ∈ G.pin) pd).mpr hd⟩,congrArg F.inc pc⟩

theorem pairPull (F : AffineFlag A n) (G : AffineFlag B k) {l : X → A} {r : X → B}
    (hl : Admissible l) (hr : Admissible r) (hit : ∃ x, l x ∈ F.before ∧ r x ∈ G.before) :
    ∃ H : AffineFlag X (k+n), (∀ x, x ∈ H.before ↔ l x ∈ F.before ∧ r x ∈ G.before) ∧
      ∀ x, x ∈ H.chosen ↔ l x ∈ F.chosen ∧ r x ∈ G.chosen := by
  obtain ⟨x,hx,hy⟩ := hit
  obtain ⟨P,pe,pc⟩ := F.pull hl ⟨x,hx⟩
  obtain ⟨Q,qe,qc⟩ := G.pull hr ⟨x,hy⟩
  obtain ⟨U,ue,uc⟩ := P.meet Q ⟨x,pe ▸ hx,qe ▸ hy⟩
  rw [pe,qe] at ue; rw [pc,qc] at uc
  exact ⟨U,fun x => ue ▸ Iff.rfl,fun x => uc ▸ Iff.rfl⟩

theorem at_zero (F : AffineFlag A 0) : SumFiber A.op F.chosen := by
  obtain ⟨B,i,t,U,lin⟩ := F
  cases t
  simpa [chosen] using lin

/-- Display the first step separately, with formulas for both endpoints. -/
theorem split (F : AffineFlag A (n+1)) :
    ∃ (B : StrategyCarrier m) (i : B → A) (K : StrategyKind (m+2)) (G : AffineFlag B n),
      Hom B A i ∧ Function.Injective i ∧ Block K A (Set.range i) ∧
      F.before = i '' G.before ∧ F.chosen = i '' G.chosen := by
  obtain ⟨T,j,t,U,lin⟩ := F
  cases t with
  | @cons _ _ C _ i k K h inj typed tail =>
    refine ⟨C,i,K,⟨T,k,tail,U,lin⟩,h,inj,typed,?_,?_⟩
    · exact (Set.range_comp i k).symm.symm
    · exact (Set.image_image i k U).symm

end StrategyCarrier.AffineFlag
end ZhukCSP
