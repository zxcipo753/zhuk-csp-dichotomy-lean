import ZhukCSP.StrongForwardImages
import ZhukCSP.LocalStrongBoxes

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {I : Type} [Fintype I]

def Subalg.familyMeet (U : I → Subalg X) (hit : ∃ x, ∀ i, x ∈ (U i).elts) : Subalg X :=
  ⟨{x | ∀ i, x ∈ (U i).elts},hit,fun s z h i => (U i).closed s z (fun j => h j i)⟩

theorem strong_family_meet (U : I → Subalg X) (paths : ∀ i, Strong (U i) (Subalg.full X))
    (hit : ∃ x, ∀ i, x ∈ (U i).elts) : Strong (Subalg.familyMeet U hit) (Subalg.full X) := by
  classical
  obtain ⟨a,ha⟩ := hit
  let W (s : Finset I) : Subalg X := ⟨{x | ∀ i ∈ s, x ∈ (U i).elts},⟨a,fun i _ => ha i⟩,
    fun t z h i hi => (U i).closed t z (fun j => h j i hi)⟩
  have go (s : Finset I) : Strong (W s) (Subalg.full X) := by
    induction s using Finset.induction_on with
    | empty =>
      have e : W ∅ = Subalg.full X := Subalg.ext (by ext x; simp [W,Subalg.full])
      exact e.symm ▸ Strong.refl _
    | insert i s _ ih =>
      have ne : ((W s).elts ∩ (U i).elts).Nonempty := ⟨a,fun j _ => ha j,ha i⟩
      have e : (W s).meet (U i) ne = W (insert i s) := by
        apply Subalg.ext; ext x; change (_ ∧ _) ↔ ∀ j ∈ insert i s, _
        rw [Finset.forall_mem_insert]; exact and_comm
      exact e ▸ strong_meet_root ih (paths i) ne
  have e : W Finset.univ = Subalg.familyMeet U ⟨a,ha⟩ := by
    apply Subalg.ext; ext x; change (∀ i ∈ Finset.univ, _) ↔ ∀ i, _; simp
  exact e ▸ go Finset.univ

variable {Y : I → StrategyCarrier m} [∀ i, Nonempty (Y i)] {f : ∀ i, X → Y i}

abbrev subdirectBox (U : ∀ i, Subalg (Y i)) (hom : ∀ i, X.Hom (Y i) (f i))
    (onto : ∀ i, Function.Surjective (f i)) (hit : ∃ x, ∀ i, f i x ∈ (U i).elts) :=
  Subalg.familyMeet (fun i => (U i).preimage (hom i) (onto i)) hit

/-- Corollary 18(r,b). The witness algebra can be any subdirect relation, with
one surjective coordinate homomorphism per position. -/
theorem subdirect_box_segment {B C : ∀ i, Subalg (Y i)} (hom : ∀ i, X.Hom (Y i) (f i))
    (onto : ∀ i, Function.Surjective (f i)) (base : ∀ i, Strong (B i) (Subalg.full (Y i)))
    (p : ∀ i, Strong (C i) (B i)) (hit : ∃ x, ∀ i, f i x ∈ (C i).elts) :
    ∃ old, Strong (subdirectBox B hom onto old) (Subalg.full X) ∧
      Strong (subdirectBox C hom onto hit) (subdirectBox B hom onto old) := by
  have sub i := (p i).subset
  have old : ∃ x, ∀ i, f i x ∈ (B i).elts := by obtain ⟨x,h⟩ := hit; exact ⟨x,fun i => sub i (h i)⟩
  have b := strong_family_meet _ (fun i => strong_pull (hom i) (onto i) (base i)) old
  have c := strong_family_meet _ (fun i => strong_pull (hom i) (onto i) ((p i).trans (base i))) hit
  exact ⟨old,b,strong_of_included c b (fun _ h i => sub i (h i))⟩

/-- Corollary 18(r1,b1). -/
theorem subdirect_box_projection {Z : StrategyCarrier m} [Nonempty Z] {g : X → Z} (hg : X.Hom Z g)
    (sur : Function.Surjective g) {B C : ∀ i, Subalg (Y i)} (hom : ∀ i, X.Hom (Y i) (f i))
    (onto : ∀ i, Function.Surjective (f i)) (base : ∀ i, Strong (B i) (Subalg.full (Y i)))
    (p : ∀ i, Strong (C i) (B i)) (hit : ∃ x, ∀ i, f i x ∈ (C i).elts) :
    ∃ old, Strong ((subdirectBox B hom onto old).image hg) (Subalg.full Z) ∧
      Strong ((subdirectBox C hom onto hit).image hg) ((subdirectBox B hom onto old).image hg) := by
  obtain ⟨old,b,c⟩ := subdirect_box_segment hom onto base p hit
  exact ⟨old,forward_strong_root hg sur b,forward_strong_segment hg sur b c⟩

end ZhukCSP.Simplified

