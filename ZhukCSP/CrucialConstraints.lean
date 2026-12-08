import ZhukCSP.SafeRestriction

namespace ZhukCSP

/-- Minimize the upward-closed family of permitted constraints that still
excludes the box. Each surviving minimal constraint has a reduced witness
simultaneously satisfying all its strict weakenings and all the other minimal
constraints. The permitted family can be restricted to the original scopes. -/
theorem exists_crucial_family [Finite X] (allowed : Set (Set X)) (box : Set X)
    (nonempty : box.Nonempty) (bad : ¬ ∃ x ∈ box, ∀ P ∈ allowed, x ∈ P) :
    ∃ L : Set (Set X), L ⊆ allowed ∧ L.Nonempty ∧ (¬ ∃ x ∈ box, ∀ P ∈ L, x ∈ P) ∧
      ∀ P ∈ L, ∃ x ∈ box, x ∉ P ∧ (∀ Q ∈ L, Q ≠ P → x ∈ Q) ∧
        ∀ Q ∈ allowed, P ⊂ Q → x ∈ Q := by
  classical
  let good (U : Set (Set X)) := U ⊆ allowed ∧
    (∀ P ∈ U, ∀ Q ∈ allowed, P ⊆ Q → Q ∈ U) ∧ ¬ ∃ x ∈ box, ∀ P ∈ U, x ∈ P
  have seed : good allowed := ⟨Set.Subset.rfl,fun _ _ _ h _ => h,bad⟩
  obtain ⟨U,sub,min⟩ := exists_minimal_subset seed
  let L := {P : Set X | Minimal (· ∈ U) P}
  have below (P : Set X) (hP : P ∈ U) : ∃ Q ∈ L, Q ⊆ P := by
    obtain ⟨Q,le,h⟩ := exists_minimal_subset hP
    exact ⟨Q,h,le⟩
  have infeas : ¬ ∃ x ∈ box, ∀ P ∈ L, x ∈ P := by
    rintro ⟨x,hx,h⟩; apply min.1.2.2; refine ⟨x,hx,fun P hP => ?_⟩
    obtain ⟨Q,hQ,le⟩ := below P hP; exact le (h Q hQ)
  refine ⟨L,fun _ h => sub h.1,?_,infeas,?_⟩
  · by_contra! he; obtain ⟨x,hx⟩ := nonempty
    exact infeas ⟨x,hx,by simp [he]⟩
  · intro P hP
    let U' := U \ {P}
    have rem : ∃ x ∈ box, ∀ Q ∈ U', x ∈ Q := by
      by_contra hn
      have good' : good U' := by
        refine ⟨fun Q h => sub h.1,?_,hn⟩
        rintro Q ⟨hq,ne⟩ T ht le
        refine ⟨min.1.2.1 Q hq T ht le,?_⟩
        intro eqn; change T = P at eqn; subst T
        exact ne (Set.Subset.antisymm le (hP.2 hq le))
      have back := min.2 good' (show U' ⊆ U from fun _ h => h.1)
      exact (back hP.1).2 (Set.mem_singleton _)
    obtain ⟨x,hx,all⟩ := rem
    refine ⟨x,hx,?_,fun Q hQ ne => all Q ⟨hQ.1,ne⟩,fun Q hQ lt =>
      all Q ⟨min.1.2.1 P hP.1 Q hQ lt.le,ne_of_gt lt⟩⟩
    intro inP; apply min.1.2.2; refine ⟨x,hx,fun Q hQ => ?_⟩
    by_cases eqn : Q=P
    · exact eqn ▸ inP
    · exact all Q ⟨hQ,eqn⟩

/-- Apply crucialization to actual local relation spaces. A scope map is
surjective when its variables are distinct and values can be assigned
independently before any constraints are imposed. Every original solution
survives weakening, and the reduced witness satisfies every strict compatible
enlargement of the selected local relation. -/
theorem scoped_crucial_weakening [Finite X] {I : Type} {Y : I → Type}
    (view : ∀ i, X → Y i) (onto : ∀ i, Function.Surjective (view i))
    (M : ∀ i, Alg S (Y i)) (T : ∀ i, Set (Y i)) (closed : ∀ i, IsSubuniverse (M i) (T i))
    (box : Set X) (ne : box.Nonempty) (bad : ¬ ∃ x ∈ box, ∀ i, view i x ∈ T i) :
    ∃ L : Set (Set X), L.Nonempty ∧ (¬ ∃ x ∈ box, ∀ P ∈ L, x ∈ P) ∧
      (∀ x, (∀ i, view i x ∈ T i) → ∀ P ∈ L, x ∈ P) ∧
      ∀ P ∈ L, ∃ (i : I) (R : Set (Y i)), T i ⊆ R ∧ IsSubuniverse (M i) R ∧ P = view i ⁻¹' R ∧
        ∃ x ∈ box, view i x ∉ R ∧ (∀ Q ∈ L, Q ≠ P → x ∈ Q) ∧
          ∀ R' : Set (Y i), IsSubuniverse (M i) R' → R ⊂ R' → view i x ∈ R' := by
  classical
  let allowed : Set (Set X) := {P | ∃ (i : I) (R : Set (Y i)),
    T i ⊆ R ∧ IsSubuniverse (M i) R ∧ P = view i ⁻¹' R}
  have infeas : ¬ ∃ x ∈ box, ∀ P ∈ allowed, x ∈ P := by
    rintro ⟨x,hx,h⟩; apply bad
    exact ⟨x,hx,fun i => h _ ⟨i,T i,Set.Subset.rfl,closed i,rfl⟩⟩
  obtain ⟨L,sub,hn,hbad,crucial⟩ := exists_crucial_family allowed box ne infeas
  refine ⟨L,hn,hbad,?_,?_⟩
  · intro x hx P hp; obtain ⟨i,R,le,_,rfl⟩ := sub hp
    exact le (hx i)
  · intro P hp; obtain ⟨x,hx,miss,rest,weaken⟩ := crucial P hp
    obtain ⟨i,R,le,cl,rfl⟩ := sub hp
    refine ⟨i,R,le,cl,rfl,x,hx,miss,rest,fun Q cq lt => ?_⟩
    apply weaken (view i ⁻¹' Q) ⟨i,Q,le.trans lt.le,cq,rfl⟩
    refine lt_of_le_of_ne (Set.preimage_mono lt.le) (fun eqn => lt.ne ?_)
    exact Set.preimage_injective.mpr (onto i) eqn

/-- Assignments to the whole scope include equality of repeated variables.
The tuple of a reduced all-weaker witness outside the old relation proves the
intersection part of criticality of the actual split constraint. -/
theorem critical_of_crucial_table {net : J → Table V A} {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} {C : V → Set A} (r : J) (i : Fin (net r).arity)
    (hit : HitsAllWeakenings net D w C r i) (bad : ¬ ∃ x, NetworkSolution net (restrictDomains D C) x) :
    CriticalTuple (singleAlg (w ((net r).scope i)))
      (singleAlg (piOp (fun k : {j // j ≠ i} => w ((net r).scope k.val)))) ((net r).splitRow D i) := by
  obtain ⟨x,hc,ext,h⟩ := hit
  refine ⟨x ((net r).scope i),(net r).tailOf i x,?_,h⟩
  intro hr; apply bad
  refine ⟨x.values,(restrict_solution_iff _ _).mpr ⟨⟨fun v => (x v).property,?_⟩,hc⟩⟩
  intro j; by_cases eqn : j = r
  · subst j; exact ((net r).splitRow_iff i x).mp hr
  · exact ext j eqn

end ZhukCSP
