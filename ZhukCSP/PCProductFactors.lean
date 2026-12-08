import ZhukCSP.PCStrongImages

namespace ZhukCSP

/-- A surjection from an eligible product to a PC factor depends on a
single coordinate. If every row and column were onto, two copies of
the PC factor would give a full triple, including a nondiagonal pair
in a slice where the two coordinates agree. -/
theorem pc_product_factor [Fintype A] [Fintype B] [Fintype C] [Nonempty C]
    {u : Op A m} {v : Op B m} {w : Op C m} (hu : SpecialWNU u) (hv : SpecialWNU v)
    (hw : SpecialWNU w) (cu : CenterFree u) (cv : CenterFree v) (cw : CenterFree w)
    (bf : BinaryFree (singleAlg w)) (pc : PolynomiallyComplete (singleAlg w))
    {g : A × B → C} (hg : AlgHom (singleAlg (prodOp u v)) (singleAlg w) g)
    (onto : Function.Surjective g) :
    (∀ a b d, g (a,b) = g (a,d)) ∨ ∀ a c b, g (a,b) = g (c,b) := by
  classical
  obtain ⟨⟨a₀,b₀⟩,_⟩ := onto (Classical.choice inferInstance)
  let L (a : A) (z : C) := ∃ b, g (a,b) = z
  let H (b : B) (z : C) := ∃ a, g (a,b) = z
  have lh : Compatible (singleAlg u) (singleAlg w) L := by
    intro s a z h; choose b hb using h
    exact ⟨v b,(hg s (fun j => (a j,b j))).trans (congrArg w (funext hb))⟩
  have rh : Compatible (singleAlg v) (singleAlg w) H := by
    intro s b z h; choose a ha using h
    exact ⟨u a,(hg s (fun j => (a j,b j))).trans (congrArg w (funext ha))⟩
  rcases pc_subdirect_function_or_full hu hw cu bf pc lh ⟨fun a => ⟨_,b₀,rfl⟩,
    fun z => by obtain ⟨⟨a,b⟩,e⟩ := onto z; exact ⟨a,b,e⟩⟩ with f | rows
  · exact .inl (fun a b d => (f a).unique (show L a _ from ⟨b,rfl⟩) (show L a _ from ⟨d,rfl⟩))
  rcases pc_subdirect_function_or_full hv hw cv bf pc rh ⟨fun b => ⟨_,a₀,rfl⟩,
    fun z => by obtain ⟨⟨a,b⟩,e⟩ := onto z; exact ⟨b,a,e⟩⟩ with f | cols
  · exact .inr (fun a c b => (f b).unique (show H b _ from ⟨a,rfl⟩) (show H b _ from ⟨c,rfl⟩))
  let T (a : A) (x y : C) := ∃ b, g (a₀,b) = x ∧ g (a,b) = y
  have cl : TripleCompatible u w w T := by
    intro a x y h; choose b bx by' using h
    have eqn := hg () (fun j => (a₀,b j))
    change g (u (fun _ => a₀),v b) = _ at eqn
    rw [hu.1.2.1] at eqn
    exact ⟨v b,eqn.trans (congrArg w (funext bx)),(hg () (fun j => (a j,b j))).trans (congrArg w (funext by'))⟩
  have full := pc_triple_full hu hw hw cu cw cw bf bf pc pc cl
    (fun a x => by obtain ⟨b,h⟩ := rows a₀ x; exact ⟨_,b,h,rfl⟩)
    (fun a y => by obtain ⟨b,h⟩ := rows a y; exact ⟨_,b,rfl,h⟩)
    (fun x y => by obtain ⟨b,h⟩ := rows a₀ x; obtain ⟨a,e⟩ := cols b y; exact ⟨a,b,h,e⟩)
  left; intro a b d
  obtain ⟨_,h,e⟩ := full a₀ (g (a,b)) (g (a,d))
  exact h.symm.trans e

/-- Lemma 7.17 on two factors. Intersections of fibers of such maps are
rectangular across the product cut. -/
theorem pc_product_splice [Fintype A] [Fintype B] {u : Op A m} {v : Op B m}
    (hu : SpecialWNU u) (hv : SpecialWNU v) (cu : CenterFree u) (cv : CenterFree v)
    {U : Set (A × B)} (pc : PCSubuniverse (prodOp u v) U) {a b c d} (h : (a,b) ∈ U) (k : (c,d) ∈ U) :
    (a,d) ∈ U := by
  classical
  obtain ⟨n,θ,z,good,mem⟩ := pc
  apply (mem _).mpr; intro i
  let g := Quotient.mk (θ i).toSetoid
  let w := (θ i).quotAlg.op ()
  have hg : AlgHom (singleAlg (prodOp u v)) (singleAlg w) g := quotient_hom _
  let : Nonempty (Quotient (θ i).toSetoid) := ⟨g (a,b)⟩
  rcases pc_product_factor hu hv (special_wnu_image (special_wnu_prod hu hv) hg Quotient.mk_surjective)
    cu cv (good i).2.2 (good i).2.1 (good i).1 hg Quotient.mk_surjective with l | r
  · exact (θ i).trans (Quotient.exact (l a d b)) ((mem _).mp h i)
  · exact (θ i).trans (Quotient.exact (r a c d)) ((mem _).mp k i)

end ZhukCSP
