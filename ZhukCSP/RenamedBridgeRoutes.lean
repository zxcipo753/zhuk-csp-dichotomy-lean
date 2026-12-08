import ZhukCSP.IncidenceBridges
import ZhukCSP.DividingTypeIsomorphisms

namespace ZhukCSP

/-- Rename both carriers of a bridge, transporting the full diagonal
as well as both strict projection witnesses. -/
theorem Bridge.rename_equiv {M : Alg L A} {N : Alg L B} {P : Alg L X} {Q : Alg L Y}
    (e : X ≃ A) (f : Y ≃ B) (he : AlgHom P M e) (hf : AlgHom Q N f)
    {θ : Congruence M} {φ : Congruence N} {σ : Congruence P} {τ : Congruence Q}
    (left : ∀ a b, σ.r a b ↔ θ.r (e a) (e b)) (right : ∀ a b, τ.r a b ↔ φ.r (f a) (f b))
    (F : Bridge θ φ) : ∃ H : Bridge σ τ, ∀ a b, H.rel (a,a) (b,b) ↔ F.rel (e a,e a) (f b,f b) := by
  let T (x : X × X) (y : Y × Y) := F.rel (e x.1,e x.2) (f y.1,f y.2)
  refine ⟨{ rel := T
            closed := ?_
            stableL := fun h old => F.stableL ⟨(left _ _).mp h.1,(left _ _).mp h.2⟩ old
            stableR := fun h old => F.stableR ⟨(right _ _).mp h.1,(right _ _).mp h.2⟩ old
            left_dom := ?_, right_dom := ?_, strictL := ?_, strictR := ?_
            detects := fun old => (left _ _).trans ((F.detects old).trans (right _ _).symm) },fun _ _ => Iff.rfl⟩
  · intro s x y h
    change F.rel (e (P.op s (fun k => (x k).1)),e (P.op s (fun k => (x k).2)))
      (f (Q.op s (fun k => (y k).1)),f (Q.op s (fun k => (y k).2)))
    rw [he,he,hf,hf]
    exact F.closed s (fun k => (e (x k).1,e (x k).2)) (fun k => (f (y k).1,f (y k).2)) h
  · intro a b h
    obtain ⟨⟨c,d⟩,eqn⟩ := F.left_dom _ _ ((left _ _).mp h)
    exact ⟨(f.symm c,f.symm d),by simpa only [T,f.apply_symm_apply] using eqn⟩
  · intro c d h
    obtain ⟨⟨a,b⟩,eqn⟩ := F.right_dom _ _ ((right _ _).mp h)
    exact ⟨(e.symm a,e.symm b),by simpa only [T,e.apply_symm_apply] using eqn⟩
  · obtain ⟨⟨a,b⟩,⟨c,d⟩,hit,miss⟩ := F.strictL
    refine ⟨(e.symm a,e.symm b),(f.symm c,f.symm d),by simpa only [T,e.apply_symm_apply,f.apply_symm_apply] using hit,fun h => miss ?_⟩
    simpa only [e.apply_symm_apply] using (left _ _).mp h
  · obtain ⟨⟨a,b⟩,⟨c,d⟩,hit,miss⟩ := F.strictR
    refine ⟨(e.symm a,e.symm b),(f.symm c,f.symm d),by simpa only [T,e.apply_symm_apply,f.apply_symm_apply] using hit,fun h => miss ?_⟩
    simpa only [f.apply_symm_apply] using (right _ _).mp h

end ZhukCSP
