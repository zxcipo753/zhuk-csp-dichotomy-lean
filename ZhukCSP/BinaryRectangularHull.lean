import ZhukCSP.StrongParentLinks

namespace ZhukCSP.Simplified

/-- The least binary relation containing R and closed under the fourth-corner rule. -/
def RectHull (R : A → B → Prop) (x : A) (y : B) :=
  ∀ S : A → B → Prop, RectangularAt S → (∀ a b, R a b → S a b) → S x y

theorem rectHull_of_row {R : A → B → Prop} {a b} (row : R a b) : RectHull R a b :=
  fun _ _ incl => incl _ _ row

theorem rectHull_rectangular (R : A → B → Prop) : RectangularAt (RectHull R) :=
  fun h₁ h₂ h₃ S rect incl => rect (h₁ S rect incl) (h₂ S rect incl) (h₃ S rect incl)

theorem rectHull_flip {R : A → B → Prop} {x y} (h : RectHull R x y) : RectHull (fun b a => R a b) y x :=
  fun S rect incl => h (fun a b => S b a) (fun a b c => rect c b a) (fun a b row => incl b a row)

theorem rectHull_link {M : Alg S A} {N : Alg S B} {R Q : A → B → Prop}
    (cl : Compatible M N Q) (sd : Subdirect Q) (incl : ∀ a b, R a b → Q a b) {a x y}
    (h : RectHull R a y) (last : Q x y) : (linkedCongruence cl sd).r a x := by
  let θ := linkedCongruence cl sd
  let P (u : A) (v : B) := ∀ z, Q z v → θ.r u z
  have rect : RectangularAt P := by
    intro a b x y ax bx by' z zy
    obtain ⟨u,ux⟩ := sd.2 x
    exact θ.trans (ax u ux) (θ.trans (θ.symm (bx u ux)) (by' z zy))
  exact h P rect (fun a b r z s => ⟨0,b,incl a b r,s⟩) x last

theorem rectHull_iff_link {M : Alg S A} {N : Alg S B} {R : A → B → Prop} (cl : Compatible M N R)
    (sd : Subdirect R) (a b) : RectHull R a b ↔ ∃ z, (linkedCongruence cl sd).r a z ∧ R z b := by
  refine ⟨fun h => ?_,fun ⟨z,⟨n,p⟩,zb⟩ S rect incl => ?_⟩
  · obtain ⟨z,r⟩ := sd.2 b
    exact ⟨z,rectHull_link cl sd (fun _ _ => id) h r,r⟩
  · have walk (k) {u v} (path : overlapPower R k u v) : ∀ b, S u b ↔ S v b := by
      induction k generalizing u v with
      | zero =>
        obtain ⟨c,uc,vc⟩ := path
        exact fun b => ⟨fun h => rect (incl _ _ vc) (incl _ _ uc) h,fun h => rect (incl _ _ uc) (incl _ _ vc) h⟩
      | succ k ih =>
        obtain ⟨w,uw,vw⟩ := path
        exact fun b => (ih uw b).trans (ih vw b).symm
    exact (walk n p b).mpr (incl z b zb)

theorem rectHull_compatible {M : Alg S A} {N : Alg S B} {R : A → B → Prop} (cl : Compatible M N R)
    (sd : Subdirect R) : Compatible M N (RectHull R) := by
  intro s x y h
  choose z link row using fun j => (rectHull_iff_link cl sd _ _).mp (h j)
  exact (rectHull_iff_link cl sd _ _).mpr ⟨M.op s z,(linkedCongruence cl sd).compat s _ _ link,cl s z y row⟩

end ZhukCSP.Simplified

