import ZhukCSP.BridgeSupport

namespace ZhukCSP

/-- Lemma 7.2. It suffices to track one idempotent binary operation.
Inside a minimal closed carrier containing a small edge, take first the
column of the large relation and then the column of the small one. -/
theorem absorbing_diagonal {B : Type} [Finite B] {R U : B → B → Prop} (sub : ∀ x y, U x y → R x y)
    (diag : ∀ x, R x x) {f : B → B → B} (idem : ∀ x, f x x = x)
    (closed : ∀ {x y z w}, R x y → R z w → R (f x z) (f y w))
    (left : ∀ {x y z w}, U x y → R z w → U (f x z) (f y w))
    (right : ∀ {x y z w}, R x y → U z w → U (f x z) (f y w))
    (hit : ∃ x y, U x y) : ∃ b, U b b := by
  let viable (D : Set B) := (∀ x ∈ D, ∀ y ∈ D, f x y ∈ D) ∧ ∃ x ∈ D, ∃ y ∈ D, U x y
  obtain ⟨x,y,hxy⟩ := hit
  have start : viable Set.univ := ⟨fun _ _ _ _ => trivial,x,trivial,y,trivial,hxy⟩
  obtain ⟨D,_,minD⟩ := exists_minimal_subset start
  obtain ⟨x,hx,y,hy,edge⟩ := minD.1.2
  let N := {b ∈ D | R b y}
  have n : viable N := ⟨fun a h b k => ⟨minD.1.1 _ h.1 _ k.1,idem y ▸ closed h.2 k.2⟩,
    x,⟨hx,sub _ _ edge⟩,y,⟨hy,diag y⟩,edge⟩
  have coverN := minD.2 n (fun _ h => h.1)
  let C := {b ∈ D | U b y}
  have col (a) (h : a ∈ D) : R a y := (coverN h).2
  have combine (a) (h : a ∈ D) : f a x ∈ C :=
    ⟨minD.1.1 _ h _ hx,idem y ▸ right (col a h) edge⟩
  have c : viable C := ⟨fun a h b k => ⟨minD.1.1 _ h.1 _ k.1,idem y ▸ left h.2 (col b k.1)⟩,
    f x x,combine x hx,f y x,combine y hy,left edge (diag x)⟩
  exact ⟨y,(minD.2 c (fun _ h => h.1) hy).2⟩

end ZhukCSP
