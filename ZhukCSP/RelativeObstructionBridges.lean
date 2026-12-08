import ZhukCSP.RelativePinObstructions
import ZhukCSP.CentralObstructions

namespace ZhukCSP.Simplified

variable {I : Type} [Fintype I] {X : StrategyCarrier m} [Nonempty X] {Y : I → StrategyCarrier m}
    [∀ i, Nonempty (Y i)] {f : ∀ i, X → Y i} {B U : ∀ i, Subalg (Y i)}
    {T : I → StrongType} {σ : ∀ i, Congruence (algebra (Y i))}

/-- The precise diagonal of the bridge between two dividing coordinates in
an irredundant obstruction. This allows coincident coordinate maps. -/
def CoordinateBridge (i j : I) (f : ∀ k, X → Y k) (σ : ∀ k, Congruence (algebra (Y k))) :=
  ∃ H : Bridge (σ i) (σ j), ∀ a b, H.rel (a,a) (b,b) ↔
    ∃ x, (σ i).r a (f i x) ∧ (σ j).r (f j x) b

theorem obstruction_coordinate_pair (hom : ∀ i, X.Hom (Y i) (f i)) (onto : ∀ i, Function.Surjective (f i))
    (base : ∀ i, Strong (B i) (Subalg.full (Y i))) (edge : ∀ i, StepAt (T i) (σ i) (U i) (B i))
    (miss : ¬ ∃ x, ∀ i, f i x ∈ (U i).elts)
    (deleted : ∀ k, ∃ x, f k x ∈ (B k).elts ∧ ∀ i, i ≠ k → f i x ∈ (U i).elts) {i j : I} (ne : i ≠ j) :
    PinAlternatives (T i) (T j) ∧ ∀ t u, T i = .factor t → T j = .factor u → CoordinateBridge i j f σ := by
  obtain ⟨types,kernels⟩ := obstructed_pin_pair (fun k => strong_pull (hom k) (onto k) (base k))
    (fun k => stepAt_pull (hom k) (onto k) (edge k)) miss deleted ne
  refine ⟨types,fun t u hi hj => ?_⟩
  obtain ⟨ω,agree,diff⟩ := kernels t u hi hj
  exact span_kernel_bridge (hom i) (hom j) (onto i) (onto j) (σ i) (σ j) ω agree diff

omit [Nonempty X] [∀ i, Nonempty (Y i)] in
theorem obstruction_central_card [Nonempty I] (hom : ∀ i, X.Hom (Y i) (f i))
    (edge : ∀ i, StepAt (.localStep .central) (σ i) (U i) (B i)) (two : 2 ≤ Fintype.card I)
    (miss : ¬ ∃ x, ∀ i, f i x ∈ (U i).elts)
    (deleted : ∀ k, ∃ x, f k x ∈ (B k).elts ∧ ∀ i, i ≠ k → f i x ∈ (U i).elts) : Fintype.card I = 2 := by
  let P := {x : X | ∀ i, f i x ∈ (B i).elts}
  have cl : IsSubuniverse (algebra X) P := by
    intro s x h i
    rw [hom i s]; exact (B i).closed s _ (fun j => h j i)
  let g (i) (x : X.sub P cl) : (B i).alg := ⟨f i x.val,x.property i⟩
  have hg (i) : (X.sub P cl).Hom (B i).alg (g i) := fun s x => Subtype.ext (hom i s _)
  let _ : ∀ i, Fintype (B i).alg := fun i => (B i).alg.finite
  apply minimal_central_pair (C := fun i => (Subtype.val ⁻¹' (U i).elts : Set (B i).alg))
    (fun i => (B i).alg.special.1.2.1) (fun i => (edge i).2.2) hg two
  · rintro ⟨x,h⟩; exact miss ⟨x.val,h⟩
  · intro k; obtain ⟨x,bk,other⟩ := deleted k
    have px : x ∈ P := fun i => by by_cases e : i = k; exact e ▸ bk; exact (edge i).1.subset (other i e)
    exact ⟨⟨x,px⟩,other⟩

/-- Relative Corollary 22 at the BA, C and D level. All dividing pairs carry
the exact bridge, including the linear clause whenever the pins are linear. -/
theorem relative_obstruction_types [Nonempty I] (two : 2 ≤ Fintype.card I)
    (hom : ∀ i, X.Hom (Y i) (f i)) (onto : ∀ i, Function.Surjective (f i))
    (base : ∀ i, Strong (B i) (Subalg.full (Y i))) (edge : ∀ i, StepAt (T i) (σ i) (U i) (B i))
    (miss : ¬ ∃ x, ∀ i, f i x ∈ (U i).elts)
    (deleted : ∀ k, ∃ x, f k x ∈ (B k).elts ∧ ∀ i, i ≠ k → f i x ∈ (U i).elts) :
    (∀ i, T i = .localStep .ba) ∨ (Fintype.card I = 2 ∧ ∀ i, T i = .localStep .central) ∨
      ((∀ i, ∃ t, T i = .factor t) ∧ ∀ i j, CoordinateBridge i j f σ) := by
  classical
  have pair := fun {i j} (ne : i ≠ j) => obstruction_coordinate_pair hom onto base edge miss deleted ne
  let i := Classical.choice (inferInstance : Nonempty I)
  let _ : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j,ne⟩ := exists_ne i
  have extend (kind : StrongType → Prop) (hi : kind (T i))
      (pres : ∀ k, PinAlternatives (T i) (T k) → kind (T k)) : ∀ k, kind (T k) := by
    intro k; by_cases e : i = k
    · exact e ▸ hi
    · exact pres k (pair e).1
  rcases (pair ne.symm).1 with ⟨hb,_⟩ | ⟨hc,_⟩ | ⟨t,_,ht,_⟩
  · left; apply extend (· = .localStep .ba) hb
    intro k h; simpa [PinAlternatives,hb] using h
  · have all : ∀ k, T k = .localStep .central := by
      apply extend (· = .localStep .central) hc; intro k h; simpa [PinAlternatives,hc] using h
    exact Or.inr (Or.inl ⟨obstruction_central_card hom (fun k => all k ▸ edge k) two miss deleted,all⟩)
  · have all : ∀ k, ∃ u, T k = .factor u := by
      apply extend (fun v => ∃ u, v = .factor u) ⟨t,ht⟩
      intro k h; simpa [PinAlternatives,ht] using h
    refine Or.inr (Or.inr ⟨all,fun k l => ?_⟩)
    obtain ⟨v,hv⟩ := all k
    by_cases e : k = l
    · subst l
      have st : StepAt (.factor v) (σ k) (U k) (B k) := hv ▸ edge k
      obtain ⟨a,ha⟩ := (U k).live; obtain ⟨_,b,hb,nb⟩ := Set.ssubset_iff_exists.mp st.1
      refine ⟨Bridge.identity _ ⟨b,a,fun r => nb (factor_pin_stable st hb ha r)⟩,fun c d => ?_⟩
      obtain ⟨x,rfl⟩ := onto k c
      exact ⟨fun h => ⟨x,(σ k).refl _,h.1⟩,fun ⟨z,r,s⟩ => ⟨(σ k).trans r s,(σ k).trans r s⟩⟩
    · obtain ⟨u,hu⟩ := all l
      exact (pair e).2 v u hv hu

end ZhukCSP.Simplified

