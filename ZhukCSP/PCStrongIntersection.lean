import ZhukCSP.PCStrongImages
import ZhukCSP.PCStrategyProjection

namespace ZhukCSP

/-- A central or common-term binary step preserves a jointly attainable
family of PC pins. This is a mixed-type strategy intersection from §9.1. -/
theorem strong_meets_pc_pins {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)] [Finite X]
    {w : Op X m} {v : ∀ i, Op (A i) m} {U : Set X} (strong : AbsorberOrCenter w U) (ne : U.Nonempty)
    (hv : ∀ i, SpecialWNU (v i)) {C : ∀ i, Set (A i)} (pc : ∀ i, PCSubuniverse (v i) (C i))
    {f : ∀ i, X → A i} (hom : ∀ i, AlgHom (singleAlg w) (singleAlg (v i)) (f i))
    (onto : ∀ i, Function.Surjective (f i)) (x : X) (hit : ∀ i, f i x ∈ C i) :
    ∃ z ∈ U, ∀ i, f i z ∈ C i := by
  classical
  choose n θ a good mem using pc
  let K := (i : I) × Fin (n i)
  let Q (k : K) := Quotient (θ k.1 k.2).toSetoid
  let mk (k : K) : A k.1 → Q k := Quotient.mk _
  let g (k : K) := mk k ∘ f k.1
  let op (k : K) := (θ k.1 k.2).quotAlg.op ()
  let : (k : K) → Fintype (Q k) := fun k => Fintype.ofFinite _
  let : (k : K) → Nonempty (Q k) := fun k => ⟨g k x⟩
  let : Nonempty U := ne.to_subtype
  have hq (k : K) : AlgHom (singleAlg (v k.1)) (singleAlg (op k)) (mk k) := quotient_hom _
  have special (k : K) := special_wnu_image (hv _) (hq k) Quotient.mk_surjective
  have hg (k : K) : AlgHom (singleAlg w) (singleAlg (op k)) (g k) :=
    fun s z => (congrArg (mk k) (hom k.1 s z)).trans (hq k s _)
  have og (k : K) : Function.Surjective (g k) := Quotient.mk_surjective.comp (onto k.1)
  have lift (k : K) : AlgHom (singleAlg (subOp strong.closed)) (singleAlg (op k)) (fun z : U => g k z.val) :=
    fun s z => hg k s (Subtype.val ∘ z)
  obtain ⟨z,hz⟩ := realize_pc_pairs special (fun k => (good k.1 k.2).2.2) (fun k => (good k.1 k.2).2.1)
    (fun i _ _ => Or.inl (good i.1 i.2).1) lift
    (fun k => strong.onto ne (special k) (good k.1 k.2).2.2 (good k.1 k.2).2.1 (hg k) (og k))
    (fun k => g k x) (fun i j => by
      obtain ⟨s,hs,h1,h2⟩ := strong_preserves_pc_pair strong ne (special i) (special j)
        (good i.1 i.2).2.2 (good j.1 j.2).2.2 (good i.1 i.2).2.1 (good j.1 j.2).2.1
        (good j.1 j.2).1 (hg i) (hg j) (og i) (og j) x
      exact ⟨⟨s,hs⟩,h1,h2⟩)
  exact ⟨z.val,z.property,fun i => (mem i _).mpr (fun j =>
    (θ i j).trans (Quotient.exact (hz ⟨i,j⟩)) ((mem i _).mp (hit i) j))⟩

/-- Restrict the defining homomorphisms of a PC block to a strong
subuniverse. Every individual map is still onto its original PC algebra. -/
theorem pc_trace_on_strong [Fintype A] [Finite X] {w : Op A m} {v : Op X m}
    (hw : SpecialWNU w) {g : X → A} (hg : AlgHom (singleAlg v) (singleAlg w) g)
    (strong : AbsorberOrCenter w (Set.range g)) [Nonempty X] {C : Set A} (pc : PCSubuniverse w C) :
    PCSubuniverse v (g ⁻¹' C) := by
  classical
  obtain ⟨n,θ,c,good,mem⟩ := pc
  have eqn : g ⁻¹' C = {x | ∀ i, (θ i).r (g x) (c i)} := Set.ext (fun x => mem _)
  rw [eqn]; apply pc_finite_inter (C := fun i => {x | (θ i).r (g x) (c i)}); intro i
  let mk := Quotient.mk (θ i).toSetoid
  let op := (θ i).quotAlg.op ()
  have hq : AlgHom (singleAlg w) (singleAlg op) mk := quotient_hom _
  have hv := special_wnu_image hw hq Quotient.mk_surjective
  have onto : Function.Surjective (mk ∘ g) := by
    intro b
    obtain ⟨⟨y,⟨x,rfl⟩⟩,e⟩ := strong.onto (Set.range_nonempty g) hv (good i).2.2 (good i).2.1 hq
      Quotient.mk_surjective b
    exact ⟨x,e⟩
  rw [show {x | (θ i).r (g x) (c i)} = {x | (mk ∘ g) x = mk (c i)} from
    Set.ext (fun _ => ⟨Quotient.sound,Quotient.exact⟩)]
  exact pc_hom_fiber hv (fun s z => (congrArg mk (hg s z)).trans (hq s _)) onto
    (good i).1 (good i).2.1 (good i).2.2 _

end ZhukCSP
