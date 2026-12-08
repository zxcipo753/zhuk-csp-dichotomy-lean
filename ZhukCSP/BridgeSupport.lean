import ZhukCSP.BridgeLatin

namespace ZhukCSP

theorem exists_minimal_subset [Finite A] {P : Set A → Prop} {U : Set A} (h : P U) :
    ∃ V : Set A, V ⊆ U ∧ Minimal P V :=
  Finite.exists_le_maximal (α := (Set A)ᵒᵈ) h

theorem exists_minimal_reflexive [Fintype A] {w : Op A m} {E : A → A → Prop}
    (cl : Compatible (singleAlg w) (singleAlg w) E) (refl : ∀ a, E a a)
    (ne : ∃ a b, E a b ∧ a ≠ b) :
    ∃ Q, MinimalReflexive w Q ∧ ∀ a b, Q a b → E a b := by
  classical
  let P (U : Set (A × A)) := Compatible (singleAlg w) (singleAlg w) (fun a b => (a,b) ∈ U) ∧
    (∀ a, (a,a) ∈ U) ∧ ∃ a b, (a,b) ∈ U ∧ a ≠ b
  obtain ⟨U,sub,min⟩ := exists_minimal_subset (show P {q | E q.1 q.2} from ⟨cl,refl,ne⟩)
  refine ⟨fun a b => (a,b) ∈ U,⟨min.1.1,min.1.2.1,min.1.2.2,?_⟩,fun a b h => sub (a := (a,b)) h⟩
  intro Q hQ rQ le nQ a b hab
  have other : P {q : A × A | Q q.1 q.2} := ⟨hQ,rQ,nQ⟩
  have back := min.2 other (fun q h => le q.1 q.2 h)
  exact back (a := (a,b)) hab

/-- Restriction of a special WNU to any closed carrier commutes with the
inclusion, including the iterated one-exception identity. -/
def subOp {w : Op A m} {U : Set A} (cl : IsSubuniverse (singleAlg w) U) : Op U m :=
  fun x => ⟨w (Subtype.val ∘ x),cl () _ (fun i => (x i).property)⟩

theorem special_wnu_subOp {w : Op A m} {U : Set A} (hw : SpecialWNU w)
    (cl : IsSubuniverse (singleAlg w) U) : SpecialWNU (subOp cl) := by
  refine ⟨⟨hw.1.1,fun a => Subtype.ext (hw.1.2.1 a.val),?_⟩,?_⟩
  · intro a b i j; apply Subtype.ext
    simp only [subOp,map_spike]; exact hw.1.2.2 _ _ _ _
  · intro a b i; apply Subtype.ext
    simp only [subOp,map_spike]; exact hw.2 _ _ _

/-- A minimal carrier containing an unequal support edge, followed by a
minimal reflexive support inside it, gives a prime-field sum subalgebra. -/
theorem exists_prime_bridge_core [Fintype A] {w : Op A m} (hw : SpecialWNU w)
    {E : A → A → Prop} (e : MinimalReflexive w E) (F : DiagonalBridge w E) :
    ∃ (U : Set A) (cl : IsSubuniverse (singleAlg w) U) (Q : U → U → Prop),
      MinimalReflexive (subOp cl) Q ∧ (∀ a b, Q a b → E a.val b.val) ∧
      ∃ (p : Nat) (_ : p.Prime) (f : U ≃ ZMod p), ∀ x, f (subOp cl x) = ∑ i, f (x i) := by
  classical
  let P (U : Set A) := IsSubuniverse (singleAlg w) U ∧ ∃ a ∈ U, ∃ b ∈ U, E a b ∧ a ≠ b
  have seed : P Set.univ := by
    obtain ⟨a,b,h,n⟩ := e.proper; exact ⟨fun _ _ _ => trivial,a,trivial,b,trivial,h,n⟩
  obtain ⟨U,_,min⟩ := exists_minimal_subset seed
  obtain ⟨cl,a,ha,b,hb,hab,ne⟩ := min.1
  let v := subOp cl
  let E' (a b : U) := E a.val b.val
  have ce : Compatible (singleAlg v) (singleAlg v) E' := fun s x y h => e.closed s _ _ h
  have neq : (⟨a,ha⟩ : U) ≠ ⟨b,hb⟩ := fun g => ne (congrArg Subtype.val g)
  let _ : Nontrivial U := ⟨⟨_,_,neq⟩⟩
  obtain ⟨Q,hQ,le⟩ := exists_minimal_reflexive ce (fun x => e.refl x.val)
    ⟨⟨a,ha⟩,⟨b,hb⟩,hab,neq⟩
  let G : DiagonalBridge v Q := {
    rel a b c d := F.rel a.val b.val c.val d.val
    closed := fun x y z t h => F.closed _ _ _ _ h
    diag := fun a b => F.diag _ _
    identical := fun {a b} h => F.identical (le a b h)
    detects := fun h => Subtype.ext_iff.trans ((F.detects h).trans Subtype.ext_iff.symm)
    symm := fun h => F.symm h }
  refine ⟨U,cl,Q,hQ,le,minimal_bridge_prime (special_wnu_subOp hw cl) hQ G ?_⟩
  rintro V vc ⟨c,hc,d,hd,hcd,cd⟩ z
  have pv : P (Subtype.val '' V) := by
    constructor
    · intro s x hx; choose y hy hxy using hx
      exact ⟨v y,vc s y hy,congrArg w (funext hxy)⟩
    · exact ⟨_,⟨c,hc,rfl⟩,_,⟨d,hd,rfl⟩,le _ _ hcd,fun eq => cd (Subtype.ext eq)⟩
  have sub : Subtype.val '' V ⊆ U := by rintro _ ⟨c,_,rfl⟩; exact c.property
  obtain ⟨j,hj,hz⟩ := min.2 pv sub z.property
  exact (show j = z from Subtype.ext hz) ▸ hj

end ZhukCSP
