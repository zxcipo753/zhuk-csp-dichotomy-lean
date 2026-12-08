import ZhukCSP.LatinAffine

namespace ZhukCSP

/-- After taking the quotient by the congruence and composing a bridge with
its converse, it compares equality of pairs, contains its support diagonally,
and connects every two diagonal pairs. -/
structure DiagonalBridge (w : Op A m) (E : A → A → Prop) where
  rel : A → A → A → A → Prop
  closed : ∀ x y z t, (∀ i, rel (x i) (y i) (z i) (t i)) → rel (w x) (w y) (w z) (w t)
  diag : ∀ a b, rel a a b b
  identical : ∀ {a b}, E a b → rel a b a b
  detects : ∀ {a b c d}, rel a b c d → (a = b ↔ c = d)
  symm : ∀ {a b c d}, rel a b c d → rel c d a b

/-- A compatible reflexive support of a full-diagonal bridge cannot consist
of the diagonal and a single oriented edge. Along every edge of the Boolean
cube of inputs, equality of the two outputs depends only on its coordinate. -/
theorem bridge_has_another_edge {w : Op A m} (hw : IsWNU w) {E : A → A → Prop}
    (cl : Compatible (singleAlg w) (singleAlg w) E) (refl : ∀ a, E a a)
    (F : DiagonalBridge w E) {a b : A} (ab : E a b) (ne : a ≠ b) :
    ∃ c d, E c d ∧ c ≠ d ∧ (c ≠ a ∨ d ≠ b) := by
  classical
  by_contra! only
  let vals (U : Finset (Fin m)) (i : Fin m) := if i ∈ U then b else a
  have empty : vals ∅ = fun _ => a := by funext; simp [vals]
  have full : vals Finset.univ = fun _ => b := by funext; simp [vals]
  have step (U : Finset (Fin m)) (k : Fin m) (hk : k ∉ U) :
      (w (vals U) = w (vals (insert k U)) ↔ a = w (spike k a b)) ∧
      E (w (vals U)) (w (vals (insert k U))) := by
    have rel := F.closed (vals U) (vals (insert k U)) (fun _ => a) (spike k a b) (fun i => by
      by_cases hi : i = k
      · subst i; simpa [vals,hk,spike] using F.identical ab
      · simpa [vals,hi,spike] using F.diag (vals U i) a)
    rw [hw.2.1] at rel
    have edges (i : Fin m) : E (vals U i) (vals (insert k U) i) := by
      by_cases hi : i = k
      · subst i; simpa [vals,hk] using ab
      · simpa only [vals,Finset.mem_insert,hi,false_or] using refl (vals U i)
    exact ⟨F.detects rel,cl () _ _ edges⟩
  let i : Fin m := ⟨0,by have := hw.1; omega⟩
  let j : Fin m := ⟨1,by have := hw.1; omega⟩
  have ji : j ≠ i := by simp [i,j]
  by_cases e : a = w (spike i a b)
  · have same (U : Finset (Fin m)) : w (vals U) = a := by
      induction U using Finset.induction_on with
      | empty => rw [empty,hw.2.1]
      | insert k U hk ih => exact ((step U k hk).1.mpr (e.trans (hw.2.2 a b i k))).symm.trans ih
    exact ne (by simpa only [full,hw.2.1 b] using (same Finset.univ).symm)
  · have change (U : Finset (Fin m)) (k : Fin m) (hk : k ∉ U) :
        w (vals U) = a ∧ w (vals (insert k U)) = b := by
      have h := step U k hk
      have d : w (vals U) ≠ w (vals (insert k U)) := fun g => e ((h.1.mp g).trans (hw.2.2 a b k i))
      exact only _ _ h.2 d
    have h1 := (change ∅ i (by simp)).2
    have h2 := (change (insert i ∅) j (by simp [ji])).1
    exact ne (h2.symm.trans h1)

/-- Minimality is taken among compatible reflexive relations containing an
unequal pair; the relation need not be symmetric or transitive. -/
structure MinimalReflexive (w : Op A m) (E : A → A → Prop) : Prop where
  closed : Compatible (singleAlg w) (singleAlg w) E
  refl : ∀ a, E a a
  proper : ∃ a b, E a b ∧ a ≠ b
  minimal : ∀ Q : A → A → Prop, Compatible (singleAlg w) (singleAlg w) Q →
    (∀ a, Q a a) → (∀ a b, Q a b → E a b) → (∃ a b, Q a b ∧ a ≠ b) →
    ∀ a b, E a b → Q a b

/-- On a smallest subuniverse carrying an off-diagonal edge, each fiber
which contains such an edge is full. Two distinct oriented edges then force
the whole square. -/
theorem minimal_bridge_full {w : Op A m} (hw : IsWNU w) {E : A → A → Prop}
    (e : MinimalReflexive w E) (F : DiagonalBridge w E)
    (small : ∀ U : Set A, IsSubuniverse (singleAlg w) U →
      (∃ a ∈ U, ∃ b ∈ U, E a b ∧ a ≠ b) → ∀ a, a ∈ U) : ∀ a b, E a b := by
  have row {a b} (h : E a b) (ne : a ≠ b) : ∀ c, E a c := by
    apply small {c | E a c} _ ⟨a,e.refl a,b,h,h,ne⟩
    intro s x hx; change E a (w x)
    exact (hw.2.1 a) ▸ e.closed s (fun _ => a) x hx
  have col {a b} (h : E a b) (ne : a ≠ b) : ∀ c, E c b := by
    apply small {c | E c b} _ ⟨a,h,b,e.refl b,h,ne⟩
    intro s x hx; change E (w x) b
    exact (hw.2.1 b) ▸ e.closed s x (fun _ => b) hx
  obtain ⟨a,b,h,n⟩ := e.proper
  have almost {x y : A} (p : x ≠ b ∨ y ≠ a) : E x y := by
    rcases p with p | p
    · exact row (col h n x) p y
    · exact col (row h n y) p.symm x
  obtain ⟨c,d,g,cd,hg⟩ := bridge_has_another_edge hw e.closed e.refl F h n
  have back : E b a := by
    rcases hg with ca | db
    · exact col (row g cd a) ca b
    · exact row (col g cd b) db.symm a
  intro x y; by_cases xb : x = b
  · subst x; by_cases ya : y = a
    · simpa [ya] using back
    · exact almost (Or.inr ya)
  · exact almost (Or.inl xb)

end ZhukCSP
