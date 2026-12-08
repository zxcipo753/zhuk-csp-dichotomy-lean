import ZhukCSP.PCDiagonalFibers
import ZhukCSP.PCDiagonalQuotient

namespace ZhukCSP

/-- The minimal-carrier argument for Lemma 7.19. At a point seeing every
color the outgoing neighborhood is the whole carrier. A functional slice
gives a quotient, while a full fiber gives a full diagonal. -/
theorem pc_diagonal_minimal [Fintype A] [Nonempty A] [Fintype B] {w : Op A m} {v : Op B m}
    (hw : SpecialWNU w) (cf : CenterFree w) (bf : BinaryFree (singleAlg w))
    (pc : PolynomiallyComplete (singleAlg w)) (iv : Idempotent v)
    {R : A → B → B → Prop} (cl : TripleCompatible w v v R) (rows : ∀ a, ∃ b c, R a b c)
    (diag : ∀ b, ∃ a, R a b b) (minimal : ∀ U : Set B, IsSubuniverse (singleAlg v) U →
      (∀ a, ∃ b ∈ U, ∃ c ∈ U, R a b c) → ∀ b, b ∈ U) : ∀ a, ∃ b, R a b b := by
  let L a b := ∃ c, R a b c
  have lc : Compatible (singleAlg w) (singleAlg v) L := by
    intro _ a b h; choose c hc using h; exact ⟨v c,cl a b c hc⟩
  rcases pc_subdirect_fibers pc lc ⟨rows,fun b => (diag b).imp (fun _ h => ⟨b,h⟩)⟩ with fn | ⟨b,all⟩
  · intro a; obtain ⟨b,c,h⟩ := rows a; obtain ⟨d,k⟩ := diag b
    exact ⟨b,((fn b).unique (show L a b from ⟨c,h⟩) (show L d b from ⟨b,k⟩)) ▸ k⟩
  let U := {c | ∃ a, R a b c}
  have sub : IsSubuniverse (singleAlg v) U := by
    intro _ x h; choose a ha using h; exact ⟨w a,iv b ▸ cl a (fun _ => b) x ha⟩
  have cover := minimal U sub (fun a => by obtain ⟨c,hc⟩ := all a; exact ⟨b,diag b,c,⟨a,hc⟩,hc⟩)
  have slice : Compatible (singleAlg w) (singleAlg v) (fun a c => R a b c) :=
    fun _ a c h => iv b ▸ cl a (fun _ => b) c h
  rcases pc_subdirect_fibers pc slice ⟨all,cover⟩ with fn | ⟨c,hc⟩
  · let g (c : B) := (fn c).choose
    have spec (c) : R (g c) b c := (fn c).choose_spec.1
    have onto : Function.Surjective g := by
      intro a; obtain ⟨c,h⟩ := all a; exact ⟨c,(fn c).unique (spec c) h⟩
    have hom : AlgHom (singleAlg v) (singleAlg w) g := fun s x =>
      (fn _).unique (spec _) (slice s (g ∘ x) x (fun i => spec _))
    rcases pc_quotient_diagonal hw cf bf pc cl rows diag hom onto with solved | ⟨e,allE⟩
    · exact solved
    · have cls : IsSubuniverse (singleAlg v) {d | g d = e} := by
        intro s x h; exact (hom s x).trans ((congrArg w (funext h)).trans (hw.1.2.1 e))
      have const := minimal _ cls (fun a => by
        obtain ⟨x,y,hx,hy,h⟩ := allE a; exact ⟨x,hx,y,hy,h⟩)
      intro a; obtain ⟨c,hc⟩ := onto a; obtain ⟨d,hd⟩ := diag b; obtain ⟨k,hk⟩ := onto d
      exact ⟨b,(hc.symm.trans ((const c).trans ((const k).symm.trans hk))) ▸ hd⟩
  · obtain ⟨z,hz⟩ := pc_full_diagonal hw cf bf pc iv cl diag ⟨b,c,hc⟩
    exact fun a => ⟨z,hz a⟩

/-- Lemma 7.19. Identifying two coordinates that realize every point on
their diagonal preserves surjectivity onto a PC factor. -/
theorem zhuk_7_19 [Fintype A] [Nonempty A] [Fintype B] {w : Op A m} {v : Op B m}
    (hw : SpecialWNU w) (cf : CenterFree w) (bf : BinaryFree (singleAlg w))
    (pc : PolynomiallyComplete (singleAlg w)) (iv : Idempotent v)
    {R : A → B → B → Prop} (cl : TripleCompatible w v v R) (rows : ∀ a, ∃ b c, R a b c)
    (diag : ∀ b, ∃ a, R a b b) : ∀ a, ∃ b, R a b b := by
  classical
  let good (U : Set B) := IsSubuniverse (singleAlg v) U ∧ ∀ a, ∃ b ∈ U, ∃ c ∈ U, R a b c
  have init : good Set.univ := ⟨fun _ _ _ => trivial,fun a => by
    obtain ⟨b,c,h⟩ := rows a; exact ⟨b,trivial,c,trivial,h⟩⟩
  obtain ⟨U,_,hU⟩ := exists_minimal_subset init
  let u := subOp hU.1.1
  let T (a : A) (b c : U) := R a b.val c.val
  have inside (a) : ∃ b c : U, T a b c := by
    obtain ⟨b,hb,c,hc,h⟩ := hU.1.2 a; exact ⟨⟨b,hb⟩,⟨c,hc⟩,h⟩
  have minimal (Z : Set U) (closed : IsSubuniverse (singleAlg u) Z)
      (all : ∀ a, ∃ b ∈ Z, ∃ c ∈ Z, T a b c) : ∀ b, b ∈ Z := by
    have cls : IsSubuniverse (singleAlg v) (Subtype.val '' Z) := by
      intro s x h; choose z hz eqn using h; exact ⟨u z,closed s z hz,congrArg v (funext eqn)⟩
    have full := hU.2 (show good (Subtype.val '' Z) from ⟨cls,fun a => by
      obtain ⟨b,hb,c,hc,h⟩ := all a; exact ⟨_,⟨b,hb,rfl⟩,_,⟨c,hc,rfl⟩,h⟩⟩)
      (fun _ ⟨z,_,e⟩ => e ▸ z.property)
    intro b; obtain ⟨c,h,e⟩ := full b.property; exact (Subtype.ext e : c = b) ▸ h
  intro a
  obtain ⟨b,h⟩ := pc_diagonal_minimal hw cf bf pc (fun x : U => Subtype.ext (iv x.val))
    (R := T) (v := u) (fun a b c h => cl a _ _ h) inside (fun b => diag b.val) minimal a
  exact ⟨b.val,h⟩

end ZhukCSP
