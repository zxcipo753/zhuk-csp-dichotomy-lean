import ZhukCSP.LinearSharedRows
import ZhukCSP.MinimalProjections

namespace ZhukCSP

open LinearShared

/-- Zhuk 8.14. The shared-tail relation of the parent formula, with an
exposed prime-kernel tag for every hidden variable, restricts to exactly
the incidence of the reduced formula. The three-row minor is evaluated on
full solutions before projecting. -/
theorem zhuk_8_14 {V : Type} {A : V → Type} {w : ∀ i, Op (A i) (m+2)} (hi : ∀ i, Idempotent (w i))
    {R : Set ((v : V) → A v)} (cl : IsSubuniverse (singleAlg (piOp w)) R)
    {C : (v : V) → Set (A v)} (minimal : ∀ v, Minimal (fun B => B.Nonempty ∧ LinearStrategyBlock (w v) B) (C v))
    (u : V) (O : Set V) (full : ∀ a ∈ C u, ∃ x ∈ R, (∀ v, x v ∈ C v) ∧ x u = a)
    (rect : RectangularAt (projection {s ∈ R | ∀ v, s v ∈ C v} u O))
    {a b : A u} (ha : a ∈ C u) (hb : b ∈ C u) :
    Shared (tagged w R u O) a b ↔ Shared (projection {s ∈ R | ∀ v, s v ∈ C v} u O) a b := by
  classical
  let B := {s ∈ R | ∀ v, s v ∈ C v}
  have common (v) {x y} (hx : x ∈ C v) (hy : y ∈ C v) : (primeKernel (w v)).r x y :=
    (congrArg (x ∈ ·) ((minimal_linear_iff_class (hi v) y hy).mp (minimal v))).mp hx
  have pairs {x y : (v : V) → A v} (hx : x ∈ B) (hy : y ∈ B)
      (e : ∀ j : O, x j.val = y j.val) : Shared (projection B u O) (x u) (y u) :=
    ⟨fun j => y j.val,⟨x,hx,rfl,e⟩,y,hy,rfl,fun _ => rfl⟩
  rw [shared_tagged_iff]
  constructor
  · rintro ⟨x,hx,y,hy,xa,yb,tails,hidden⟩
    obtain ⟨s,hs,sc,sa⟩ := full a ha
    obtain ⟨t,ht,tc,tb⟩ := full b hb
    have xy (v) : (primeKernel (w v)).r (x v) (y v) := by
      by_cases eu : v = u
      · subst v; rw [xa,yb]; exact common u ha hb
      by_cases ex : v ∈ O
      · rw [tails ⟨v,ex⟩]
      · exact hidden ⟨v,eu,ex⟩
    have p (s d : (v : V) → A v) (hs : s ∈ R) (cs : ∀ v, s v ∈ C v) (hd : d ∈ R) : mix w s d d ∈ B :=
      ⟨mix_mem w cl hs hd hd,fun v => (minimal v).1.2.2 _ _ (kernel_mix_left (hi v) _ _) (cs v)⟩
    have q (g h : (v : V) → A v) (hg : g ∈ R) (hh : h ∈ R)
        (same : ∀ v, (primeKernel (w v)).r (g v) (h v)) : mix w g h t ∈ B :=
      ⟨mix_mem w cl hg hh ht,fun v => (minimal v).1.2.2 _ _ (kernel_mix_right (hi v) _ (same v)) (tc v)⟩
    have ac := pairs (p s x hs sc hx) (p s y hs sc hy)
      (fun j => by simp only [mix,tails j])
    have cb := pairs (q x y hx hy xy) (q y y hy hy (fun _ => (primeKernel _).refl _))
      (fun j => by simp only [mix,tails j])
    simp only [mix,sa,xa,yb,tb,heap_diag (hi u)] at ac cb
    obtain ⟨l,al,cl'⟩ := ac
    obtain ⟨r,cr,br⟩ := cb
    exact ⟨r,rect al cl' cr,br⟩
  · rintro ⟨tail,⟨x,⟨hx,cx⟩,xa,xt⟩,y,⟨hy,cy⟩,yb,yt⟩
    exact ⟨x,hx,y,hy,xa,yb,fun i => (xt i).trans (yt i).symm,fun j => common j.val (cx _) (cy _)⟩

/-- Network form. The unary surjections required above follow from the
subdirect reduced solution set on the exposed coordinate. -/
theorem linear_incidence_network {D : Domains V A} {net : J → Table V A} {w : ∀ v, Op (DomainAt D v) (m+2)}
    (hi : ∀ v, Idempotent (w v)) (cl : ∀ r, (net r).CompatibleOn D w) {E : Domains V A} (le : E ⊆ D)
    (minimal : ∀ v, Minimal (fun B => B.Nonempty ∧ LinearStrategyBlock (w v) B) (domainFiber D E v))
    (sd : SolutionsSubdirect net E) (u : V) (O : Set V)
    (rect : RectangularAt (projection {s ∈ tableSolutions net D | ∀ v, s v ∈ domainFiber D E v} u O))
    {a b : DomainAt D u} (ha : a ∈ domainFiber D E u) (hb : b ∈ domainFiber D E u) :
    Shared (tagged w (tableSolutions net D) u O) a b ↔
      Shared (projection {s ∈ tableSolutions net D | ∀ v, s v ∈ domainFiber D E v} u O) a b := by
  apply zhuk_8_14 hi (tableSolutions_closed cl) minimal u O _ rect ha hb
  intro x hx
  obtain ⟨s,hs,e⟩ := sd u x.val hx
  exact ⟨fun v => ⟨s v,le (hs.1 v)⟩,hs.2,hs.1,Subtype.ext e⟩

end ZhukCSP
