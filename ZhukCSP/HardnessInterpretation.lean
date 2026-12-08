import ZhukCSP.HardnessFactor
import ZhukCSP.BooleanGadgets

namespace ZhukCSP
namespace BooleanFactor

variable {T : Template S A} (F : BooleanFactor T)

/-- Pull back a Boolean relation, requiring one valid representative per block. -/
def pull (P : (V → Bool) → Prop) (z : V × Fin F.dim → A) :=
  ∃ x : V → F.domain, (∀ i j, (x i).val j = z (i,j)) ∧ P (F.q ∘ x)

theorem pull_spec (P : (V → Bool) → Prop) (x : V → F.domain) :
    F.pull P (fun z => (x z.1).val z.2) ↔ P (F.q ∘ x) := by
  constructor
  · rintro ⟨y,h,g⟩
    exact (show y = x from funext (fun i => Subtype.ext (funext (h i)))) ▸ g
  · exact fun h => ⟨x,fun _ _ => rfl,h⟩

/-- The output blocks decode to a single input row. This applies to every
Boolean relation, including all eight signed clauses. -/
theorem pull_invariant (P : (V → Bool) → Prop) : Invariant T (F.pull P) := by
  intro n _ f hf z hz
  obtain ⟨i,hi⟩ := F.project f hf
  choose x hx sat using hz
  choose y hy he using fun v => hi (fun l => x l v)
  refine ⟨y,fun v j => (hy v j).trans (congrArg f (funext (fun l => hx l v j))),?_⟩
  exact (show F.q ∘ y = F.q ∘ x i from funext he) ▸ sat i

theorem pull_pp [Fintype A] [Fintype V] (P : (V → Bool) → Prop) (ne : ∃ x, P x) :
    ∃ Q : PP S (V × Fin F.dim), ∀ z, F.pull P z ↔ Q.Holds T z := by
  obtain ⟨a,ha⟩ := ne
  choose x hx using fun i => F.onto (a i)
  have h : F.pull P (fun z => (x z.1).val z.2) := (F.pull_spec P x).2 (by rwa [show F.q ∘ x = a from funext hx])
  obtain ⟨Q,hQ,_⟩ := finite_pol_inv_bounded T ⟨_,h⟩ (F.pull_invariant P)
  exact ⟨Q,hQ⟩

theorem domain_pp [Fintype A] : PPDefinable T F.domain := by
  apply (finite_pol_inv T ⟨_,(F.onto false).choose.property⟩).2
  intro n _ f hf x hx
  obtain ⟨_,h⟩ := F.project f hf
  obtain ⟨y,hy,_⟩ := h (fun i => ⟨_,hx i⟩)
  exact (funext hy) ▸ y.property

/-- The same domain, equality and decoding map interpret any vocabulary of
nonempty Boolean relations. Only the relation formulas depend on the vocabulary. -/
noncomputable def interpretation [Fintype A] (E : Template U Bool) (hne : ∀ r, ∃ x, E.rel r x) :
    Interpretation T E := by
  classical
  let d := F.domain_pp.choose
  have hd := F.domain_pp.choose_spec
  let rep (a : {x // d.Holds T x}) : F.domain := ⟨a.val,(hd _).2 a.property⟩
  let same (x : Bool → Bool) := x false = x true
  let eqn := F.pull_pp same ⟨fun _ => false,rfl⟩
  let g r := F.pull_pp (E.rel r) (hne r)
  refine { dim := F.dim, positive := F.positive, domain := d, decode := F.q ∘ rep,
           equality := eqn.choose, graph := fun r => (g r).choose, onto := ?_,
           eq_spec := ?_, graph_spec := ?_ }
  · intro b
    obtain ⟨a,ha⟩ := F.onto b
    exact ⟨⟨a.val,(hd _).1 a.property⟩,ha⟩
  · intro a b
    let x (k : Bool) := if k then rep b else rep a
    have e : (fun z : Bool × Fin F.dim => if z.1 then b.val z.2 else a.val z.2) =
        (fun z => (x z.1).val z.2) := by funext ⟨k,j⟩; cases k <;> rfl
    rw [e]
    exact (eqn.choose_spec _).symm.trans (F.pull_spec same x)
  · intro r x
    exact ((g r).choose_spec _).symm.trans (F.pull_spec (E.rel r) (rep ∘ x))

end BooleanFactor

theorem pinned_boolean_interpretations [Fintype A] {T : Template S A}
    (none : ∀ n (w : Op A n), Poly T w → ¬ IsWNU w) :
    Nonempty (Interpretation (withPins T) oneThreeTemplate) ∧
    Nonempty (Interpretation (withPins T) clauseTemplate) := by
  obtain ⟨F,_⟩ := boolean_factor_of_no_wnu none
  exact ⟨⟨F.interpretation _ (fun _ => ⟨![true,false,false],rfl⟩)⟩,
    ⟨F.interpretation _ (fun r => ⟨_,(threeSATClause_nontrivial r).2⟩)⟩⟩

end ZhukCSP
