import ZhukCSP.PCStrategyPairs
import ZhukCSP.StrategyRefinement

namespace ZhukCSP

/-- Project the intersection of PC subuniverses in a subdirect compatible
relation. Each input block can have its own number of quotient coordinates.
Only the output algebra needs the original binary and central exclusions. -/
theorem pc_block_box_projection {I : Type} [Fintype I] {B : I → Type} [∀ i, Fintype (B i)]
    [Fintype A] [Nonempty X] {M : Alg (oneOpSig m) X} {v : ∀ i, Op (B i) m} {w : Op A m}
    (hw : SpecialWNU w) (ca : CenterFree w) (ba : BinaryFree (singleAlg w))
    (hv : ∀ i, SpecialWNU (v i)) {C : ∀ i, Set (B i)} (pc : ∀ i, PCSubuniverse (v i) (C i))
    {f : ∀ i, X → B i} (hom : ∀ i, AlgHom M (singleAlg (v i)) (f i))
    (onto : ∀ i, Function.Surjective (f i)) {g : X → A} (hg : AlgHom M (singleAlg w) g)
    (og : Function.Surjective g) (pairs : ∀ i j, ∃ x, f i x ∈ C i ∧ f j x ∈ C j) :
    let U := g '' {x | ∀ i, f i x ∈ C i}
    U.Nonempty ∧ PCSubuniverse w U := by
  classical
  choose n θ a good mem using pc
  let K := (i : I) × Fin (n i)
  let Q (k : K) := Quotient (θ k.1 k.2).toSetoid
  let mk (k : K) : B k.1 → Q k := Quotient.mk _
  let op (k : K) := (θ k.1 k.2).quotAlg.op ()
  let val (k : K) := mk k (a k.1 k.2)
  let : (k : K) → Fintype (Q k) := fun k => Fintype.ofFinite _
  let : (k : K) → Nonempty (Q k) := fun k => ⟨val k⟩
  have qhom (k : K) : AlgHom (singleAlg (v k.1)) (singleAlg (op k)) (mk k) := quotient_hom _
  have qonto (k : K) : Function.Surjective (mk k) := Quotient.mk_surjective
  have h (k : K) : AlgHom M (singleAlg (op k)) (mk k ∘ f k.1) := by
    intro s x; exact (congrArg (mk k) (hom k.1 s x)).trans (qhom k s _)
  have eqn (i) (x : B i) : x ∈ C i ↔ ∀ j, mk ⟨i,j⟩ x = val ⟨i,j⟩ :=
    (mem i x).trans ⟨fun hb j => Quotient.sound (hb j),fun hz j => Quotient.exact (hz j)⟩
  have box : {x | ∀ i, f i x ∈ C i} = {x | ∀ k : K, (mk k ∘ f k.1) x = val k} := by
    ext x; exact ⟨fun hx k => (eqn _ _).mp (hx _) _,fun hx i => (eqn _ _).mpr (fun j => hx ⟨i,j⟩)⟩
  rw [box]
  apply pc_factor_box_projection hw ca ba (fun k => special_wnu_image (hv _) (qhom k) (qonto k))
    (fun k => (good k.1 k.2).2.2) (fun k => (good k.1 k.2).2.1)
    (fun k => (good k.1 k.2).1) h (fun k => (qonto k).comp (onto k.1)) hg og val
  intro k l; obtain ⟨x,hk,hl⟩ := pairs k.1 l.1
  exact ⟨x,(eqn _ _).mp hk k.2,(eqn _ _).mp hl l.2⟩

theorem SupportTree.pc_box_projection [Fintype A] [DecidableEq A] {net : J → Table V A}
    {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (old : OneConsistent net D) (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v))
    (ca : ∀ v, CenterFree (w v)) (ba : ∀ v, BinaryFree (singleAlg (w v)))
    {C : ∀ v, Set (DomainAt D v)} (hc : ∀ v, PCSubuniverse (w v) (C v))
    {v} (t : SupportTree net v) (pairs : ∀ i j, ∃ s : t.relation D,
      s.val i ∈ C (t.label i) ∧ s.val j ∈ C (t.label j)) :
    let U := coord t.root t.label_root '' t.box C
    U.Nonempty ∧ PCSubuniverse (w v) U := by
  classical
  let := Fintype.ofFinite t.Pos
  obtain ⟨x,_⟩ := pairs t.root t.root
  let : Nonempty (t.relation D) := ⟨x⟩
  exact pc_block_box_projection (hw v) (ca v) (ba v) (fun i => hw (t.label i))
    (fun i => hc (t.label i)) (fun i => t.coord_hom cl i rfl) (fun i => t.coord_onto old i rfl)
    (t.coord_hom cl t.root t.label_root) (t.coord_onto old t.root t.label_root) pairs

end ZhukCSP
