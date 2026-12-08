import ZhukCSP.SplitCopiedAnchor
import ZhukCSP.SelfBridgeLabel

namespace ZhukCSP

/-- In a prime-labelled incidence, fix the second endpoint. The zero
label remains attainable in any absorbing block met by the star fiber. -/
theorem PrimeBridgeLabel.anchor_representative {w : Op A (m+2)} {θ : Congruence (singleAlg w)}
    {p} [Fact p.Prime] (L : PrimeBridgeLabel θ p) (hw : Idempotent w)
    (hi : Idempotent (sumOp (K := ZMod p) (m+2))) {C : Set A}
    (abs : Absorbing (singleAlg w) C Set.univ) {a x : A} (hx : x ∈ C)
    (star : congruenceStar θ x a) : ∃ b ∈ C, θ.r b a := by
  let B := {q : A × ZMod p // L.rel q.1 a q.2}
  let M : Alg (oneOpSig (m+2)) B := ⟨fun _ t =>
    ⟨(w (fun i => (t i).val.1),sumOp (m+2) (fun i => (t i).val.2)),
      by simpa only [hw a] using L.closed (fun i => (t i).val.1) (fun _ => a) (fun i => (t i).val.2) (fun i => (t i).property)⟩⟩
  obtain ⟨z,hz⟩ := (L.projection x a).mpr star
  let base : B := ⟨(a,0),(L.zero_fiber a a).mpr (θ.refl a)⟩
  let hit : B := ⟨(x,z),hz⟩
  obtain ⟨q,zero,inside⟩ := prime_zero_lifts_absorbing_box (I := Unit) p m hi (M := M)
    (N := fun _ => singleAlg w) (f := fun _ q => q.val.1) (fun _ _ _ => rfl) (U := fun _ => C)
    (fun _ => abs) (label := fun q => q.val.2) (fun _ _ => rfl) ⟨base,rfl⟩ ⟨hit,fun _ => hx⟩
  exact ⟨q.val.1,inside (), (L.detects q.property).mpr zero⟩

/-- A full-diagonal self-bridge supplies the prime label, so the split
anchor deletion needs no class-coverage hypothesis for binary or central
reductions at this incidence. -/
theorem split_copied_delete_of_absorption {V J A : Type} [Fintype A] [DecidableEq A] [DecidableEq V]
    {net : J → Table V A} {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) (m+2)}
    {H : RectangularIncidences net D w} {Ω : Set J}
    {irr : ∀ r v, (net r).mentions v → IrreducibleCongruence (H.con r v)}
    {W : Set Ω} {r : Ω} {i : Fin (net r.val).arity}
    (old : CopiedComponentFormula H Ω irr E (insert r W)) (one : OneConsistent net D) (cl : (net r.val).CompatibleOn D w)
    (hw : SpecialWNU (w ((net r.val).scope i)))
    (abs : Absorbing (singleAlg (w ((net r.val).scope i))) (domainFiber D E ((net r.val).scope i)) Set.univ)
    (F : Bridge (H.con r.val ((net r.val).scope i)) (H.con r.val ((net r.val).scope i)))
    (full : ∀ a b, F.rel (a,a) (b,b)) :
    ∃ G : Bridge (H.con r.val ((net r.val).scope i)) (H.con r.val ((net r.val).scope i)),
      (∀ a b, G.rel (a,a) (b,b) ↔ optimalDiagonal (H.con r.val ((net r.val).scope i)) a b) ∧
      Nonempty (SplitCopiedAnchor H Ω irr E W r i G false) := by
  classical
  have hi := irr r.val _ ⟨i,rfl⟩
  obtain ⟨p,hp,idem,⟨L⟩⟩ := prime_label_of_self_bridge hw hi F full
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨G,opt,_,diag⟩ := Bridge.exists_optimal_anchor hi
  exact ⟨G,opt,split_copied_after_delete old one cl diag fun _ st =>
    L.anchor_representative hw.1.2.1 idem abs (old.fitsCopied _) st⟩

end ZhukCSP
