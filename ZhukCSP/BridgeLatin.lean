import ZhukCSP.BridgeCore

namespace ZhukCSP

/-- Pinning one entry of a bridge on a minimal carrier leaves a compatible
Latin relation. Minimality of the binary support supplies existence, while
a proper nonempty unary fiber must be a singleton. -/
theorem latin_of_minimal_bridge [Nontrivial A] {w : Op A m} (hw : SpecialWNU w)
    {E : A → A → Prop} (e : MinimalReflexive w E) (F : DiagonalBridge w E)
    (small : ∀ U : Set A, IsSubuniverse (singleAlg w) U →
      (∃ a ∈ U, ∃ b ∈ U, E a b ∧ a ≠ b) → ∀ a, a ∈ U) : Nonempty (LatinWitness w) := by
  have full := minimal_bridge_full hw.1 e F small
  have front (a b c : A) : ∃ d, F.rel a b c d := by
    apply e.minimal (fun x y => ∃ t, F.rel x y c t) _ (fun x => ⟨c,F.diag x c⟩)
      (fun x y _ => full x y) _ a b (full a b)
    · intro s x y h; choose z hz using h
      refine ⟨w z,?_⟩
      exact (hw.1.2.1 c) ▸ F.closed x y (fun _ => c) z hz
    · obtain ⟨d,ne⟩ := exists_ne c
      exact ⟨c,d,⟨d,F.identical (full c d)⟩,ne.symm⟩
  have back (a b d : A) : ∃ c, F.rel a b c d := by
    apply e.minimal (fun x y => ∃ t, F.rel x y t d) _ (fun x => ⟨d,F.diag x d⟩)
      (fun x y _ => full x y) _ a b (full a b)
    · intro s x y h; choose z hz using h
      exact ⟨w z,(hw.1.2.1 d) ▸ F.closed x y z (fun _ => d) hz⟩
    · obtain ⟨c,ne⟩ := exists_ne d
      exact ⟨c,d,⟨c,F.identical (full c d)⟩,ne⟩
  have unique (P : A → Prop) (cl : IsSubuniverse (singleAlg w) P) (hit : ∃ u, P u)
      (d : A) (T : Prop) (det : ∀ x, P x → (x = d ↔ T)) : ∃! x, P x := by
    obtain ⟨a,ha⟩ := hit
    refine ⟨a,ha,fun b hb => ?_⟩
    by_contra n
    have all := small P cl ⟨b,hb,a,ha,full b a,n⟩
    obtain ⟨q,nq⟩ := exists_ne d
    exact nq ((det q (all q)).mpr ((det d (all d)).mp rfl))
  let d := Classical.choice (inferInstance : Nonempty A)
  let P a b c := F.rel a b d c
  refine ⟨⟨P,?_,?_,?_,?_⟩⟩
  · intro x y z h; change F.rel (w x) (w y) d (w z)
    exact (hw.1.2.1 d) ▸ F.closed x y (fun _ => d) z h
  · intro a b; apply unique _ _ (front a b d) d (a=b) (fun x h => eq_comm.trans (F.detects h).symm)
    intro s x h; change F.rel a b d (w x)
    simpa only [hw.1.2.1 a,hw.1.2.1 b,hw.1.2.1 d] using F.closed (fun _ => a) (fun _ => b) (fun _ => d) x h
  · intro b c; apply unique _ _ ((back d c b).imp (fun _ h => F.symm h)) b (d=c)
      (fun x h => F.detects h)
    intro s x h; change F.rel (w x) b d c
    simpa only [hw.1.2.1 b,hw.1.2.1 d,hw.1.2.1 c] using F.closed x (fun _ => b) (fun _ => d) (fun _ => c) h
  · intro a c; apply unique _ _ ((front d c a).imp (fun _ h => F.symm h)) a (d=c)
      (fun x h => eq_comm.trans (F.detects h))
    intro s x h; change F.rel a (w x) d c
    simpa only [hw.1.2.1 a,hw.1.2.1 d,hw.1.2.1 c] using F.closed (fun _ => a) x (fun _ => d) (fun _ => c) h

/-- The compatible quasigroup yields a prime sum factor. Every nonconstant
homomorphism out of this carrier is injective since its fibers are proper
subuniverses. -/
theorem minimal_bridge_prime [Fintype A] [Nontrivial A] {w : Op A m} (hw : SpecialWNU w)
    {E : A → A → Prop} (e : MinimalReflexive w E) (F : DiagonalBridge w E)
    (small : ∀ U : Set A, IsSubuniverse (singleAlg w) U →
      (∃ a ∈ U, ∃ b ∈ U, E a b ∧ a ≠ b) → ∀ a, a ∈ U) :
    ∃ (p : Nat) (_ : p.Prime) (f : A ≃ ZMod p), ∀ x, f (w x) = ∑ i, f (x i) := by
  obtain ⟨L⟩ := latin_of_minimal_bridge hw e F small
  obtain ⟨p,hp,f,surj,law⟩ := primeAffineFactor_of_latin hw L
  let _ : Fact p.Prime := ⟨hp⟩
  have idem (a : A) : sumOp m (fun _ => f a) = f a :=
    (law _).symm.trans (congrArg f (hw.1.2.1 a))
  have inj : Function.Injective f := by
    intro a b he
    by_contra ne
    let U := {x | f x = f a}
    have cl : IsSubuniverse (singleAlg w) U := by
      intro s x h; change f (w x) = f a
      exact (law x).trans ((congrArg (sumOp m) (funext h)).trans (idem a))
    have all := small U cl ⟨a,rfl,b,he.symm,minimal_bridge_full hw.1 e F small a b,ne⟩
    obtain ⟨d,hd⟩ := exists_ne (f a)
    obtain ⟨c,rfl⟩ := surj d
    exact hd (all c)
  exact ⟨p,hp,Equiv.ofBijective f ⟨inj,surj⟩,law⟩

end ZhukCSP
