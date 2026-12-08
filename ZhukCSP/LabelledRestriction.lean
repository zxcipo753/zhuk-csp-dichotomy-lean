import ZhukCSP.PCLabelLifting
import ZhukCSP.LinearLifting
import ZhukCSP.SafeRestriction

namespace ZhukCSP

/-- A compatible relaxation of a relation with the old assignments as its
zero fibre. Its nonzero fibres are allowed to overlap after projection. -/
structure LabelledRelaxation (u : Op X k) (original : Set X) (p : Nat) where
  rel : X → ZMod p → Prop
  closed : Compatible (singleAlg u) (singleAlg (sumOp k)) rel
  zero : ∀ x, rel x 0 ↔ x ∈ original

namespace LabelledRelaxation

abbrev Carrier {u : Op X k} {O : Set X} (L : LabelledRelaxation u O p) :=
  {q : X × ZMod p // L.rel q.1 q.2}

def algebra {u : Op X k} {O : Set X} (L : LabelledRelaxation u O p) :
    Alg (oneOpSig k) L.Carrier :=
  ⟨fun s x => ⟨(u (fun j => (x j).val.1),sumOp k (fun j => (x j).val.2)),
    L.closed s _ _ (fun j => (x j).property)⟩⟩

/-- A reduced solution of the weakening yields an original solution with
the same PC quotient values. Coverage concerns each individual PC factor
in the weakening, precisely the coverage used at the end of 9.7. -/
theorem restrict_pc {I : Type} [Fintype I] {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    {u : Op X (m+2)} {O : Set X} [Fact p.Prime] (L : LabelledRelaxation u O p)
    (idem : Idempotent (sumOp (K := ZMod p) (m+2))) {v : ∀ i, Op (B i) (m+2)}
    (hw : ∀ i, SpecialWNU (v i)) (cf : ∀ i, CenterFree (v i)) (bf : ∀ i, BinaryFree (singleAlg (v i)))
    (pc : ∀ i, PolynomiallyComplete (singleAlg (v i))) {f : ∀ i, X → B i}
    (hh : ∀ i, AlgHom (singleAlg u) (singleAlg (v i)) (f i))
    (cover : ∀ i b, ∃ x z, L.rel x z ∧ f i x = b)
    (old : O.Nonempty) {y z} (weak : L.rel y z) : ∃ x ∈ O, ∀ i, f i x = f i y := by
  obtain ⟨a,ha⟩ := old
  obtain ⟨q,hq,hf⟩ := prime_zero_lifts_pc_box p m idem (M := L.algebra) hw cf bf pc
    (f := fun i q => f i q.val.1) (fun i s x => hh i s _) (fun i b => by
      obtain ⟨x,t,h,e⟩ := cover i b; exact ⟨⟨(x,t),h⟩,e⟩)
    (label := fun q => q.val.2) (fun _ _ => rfl) ⟨⟨(a,0),(L.zero a).mpr ha⟩,rfl⟩ ⟨(y,z),weak⟩
  exact ⟨q.val.1,(L.zero _).mp (hq ▸ q.property),hf⟩

/-- Parameter classification for an actual labelled relaxation: only the
weakened instance must hit every parameter. No lift of a chosen parameter
in the original instance is assumed. -/
theorem parameters [AddCommGroup G] {u : Op X (m+2)} {O : Set X} [Fact p.Prime]
    (L : LabelledRelaxation u O p) (hi : Idempotent (sumOp (K := ZMod p) (m+2)))
    (hg : Idempotent (sumOp (K := G) (m+2))) {f : X → G}
    (hom : AlgHom (singleAlg u) (singleAlg (sumOp (m+2))) f)
    (covers : ∀ g, ∃ x z, L.rel x z ∧ f x = g) :
    f '' O = ∅ ∨ f '' O = Set.univ ∨
      ∃ (l : G →+ ZMod p) (c : ZMod p), Function.Surjective l ∧ f '' O = {g | l g = c} := by
  have iffLift (g) : (∃ q : L.Carrier, f q.val.1 = g ∧ q.val.2 = 0) ↔ g ∈ f '' O :=
    ⟨fun ⟨q,e,h⟩ => ⟨_,(L.zero _).mp (h ▸ q.property),e⟩,
     fun ⟨x,h,e⟩ => ⟨⟨(x,0),(L.zero x).mpr h⟩,e,rfl⟩⟩
  rcases affine_parameter_lifting p m hg hi (M := L.algebra) (param := fun q => f q.val.1)
      (label := fun q => q.val.2) (fun s _ => hom s _) (fun _ _ => rfl)
      (fun g => by obtain ⟨x,z,h,e⟩ := covers g; exact ⟨⟨(x,z),h⟩,e⟩) with none | all | ⟨l,c,onto,h⟩
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun x h => none x ((iffLift x).mpr h)))
  · exact Or.inr (Or.inl (Set.eq_univ_iff_forall.mpr (fun x => (iffLift x).mp (all x))))
  · exact Or.inr (Or.inr ⟨l,c,onto,Set.ext (fun x => (iffLift x).symm.trans (h x))⟩)

end LabelledRelaxation

/-- A rectangular critical constraint gives the prime-labelled proper
weakening in 9.15 when its anchor has a full-diagonal self-bridge. -/
theorem labelled_rectangular_weakening [Fintype A] {u : Op A (m+2)} {v : Op B (m+2)}
    (hw : SpecialWNU u) {R : A → B → Prop} (cl : Compatible (singleAlg u) (singleAlg v) R)
    (onto : ∀ a, ∃ b, R a b) (rect : RectangularAt R)
    (irr : IrreducibleCongruence (rectangularCongruence cl onto rect))
    (F : Bridge (rectangularCongruence cl onto rect) (rectangularCongruence cl onto rect))
    (full : ∀ a b, F.rel (a,a) (b,b)) :
    ∃ p, p.Prime ∧ Idempotent (sumOp (K := ZMod p) (m+2)) ∧
      ∃ L : LabelledRelaxation ((singleAlg u).prod (singleAlg v) |>.op ()) {x | R x.1 x.2} p,
        (∃ x z, L.rel x z ∧ ¬ R x.1 x.2) ∧ ∀ x, (∃ z, L.rel x z) ↔
          ∃ a, congruenceStar (rectangularCongruence cl onto rect) x.1 a ∧ R a x.2 := by
  obtain ⟨p,hp,hi,⟨label⟩⟩ := prime_label_of_self_bridge hw irr F full
  let L : LabelledRelaxation ((singleAlg u).prod (singleAlg v) |>.op ()) {x | R x.1 x.2} p := {
    rel x z := ∃ a, R a x.2 ∧ label.rel x.1 a z
    closed := by
      intro s x z hz; choose a ha hL using hz
      exact ⟨u a,cl s _ _ ha,label.closed _ _ _ hL⟩
    zero := by
      intro x
      exact ⟨fun ⟨a,h,hL⟩ => by obtain ⟨b,ha,hb⟩ := (label.zero_fiber _ _).mp hL; exact rect ha hb h,
        fun h => ⟨x.1,h,(label.zero_fiber _ _).mpr ⟨x.2,h,h⟩⟩⟩ }
  have proj (x : A × B) : (∃ z, L.rel x z) ↔ ∃ a, congruenceStar (rectangularCongruence cl onto rect) x.1 a ∧ R a x.2 := by
    constructor
    · rintro ⟨z,a,h,hL⟩; exact ⟨a,(label.projection _ _).mp ⟨z,hL⟩,h⟩
    · rintro ⟨a,ha,h⟩; obtain ⟨z,hz⟩ := (label.projection _ _).mpr ha; exact ⟨z,a,h,hz⟩
  obtain ⟨_,_,a,b,h,miss⟩ := rectangular_star_weakening cl onto rect irr
  obtain ⟨z,hz⟩ := (proj (a,b)).mpr h
  exact ⟨p,hp,hi,L,⟨(a,b),z,hz,miss⟩,proj⟩

/-- Apply a labelled row to an occurrence and conjoin the unchanged external
constraints. Both the original assignments and their relaxations use the
same variable identifications. -/
def LabelledRelaxation.on_occurrence {u : Op X k} {v : Op Y k} {R : Set Y}
    (L : LabelledRelaxation v R p) (C : Set X) (cl : IsSubuniverse (singleAlg u) C)
    (f : X → Y) (hom : AlgHom (singleAlg u) (singleAlg v) f) :
    LabelledRelaxation u (C ∩ f ⁻¹' R) p where
  rel x z := x ∈ C ∧ L.rel (f x) z
  closed s x z h := ⟨cl s x (fun i => (h i).1),
    (hom s x).symm ▸ L.closed s (f ∘ x) z (fun i => (h i).2)⟩
  zero x := and_congr_right' (L.zero (f x))

end ZhukCSP
