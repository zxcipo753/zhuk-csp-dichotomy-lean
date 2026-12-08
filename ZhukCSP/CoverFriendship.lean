import ZhukCSP.CoverDescent
import ZhukCSP.CoverIrreducibility

namespace ZhukCSP

/-- The neighbors of one stable variable, as they occur in successive
instances. An old edge can only disappear. A newly born neighbor replaces
its parent, who loses that edge at the same transition (9.12 and 9.14). -/
structure NeighborHistory (X : Type) where
  live : Nat → Finset X
  born : X → Nat
  parent : X → X
  depth : X → Nat
  present : ∀ {x t}, x ∈ live t → born x ≤ t
  old : ∀ {t x}, x ∈ live (t+1) → born x ≤ t → x ∈ live t
  weaker : ∀ x, 0 < born x → depth (parent x) < depth x

namespace NeighborHistory

variable (F : NeighborHistory X)

theorem roll_back {x a b} (le : a ≤ b) (born : F.born x ≤ a) (h : x ∈ F.live b) :
    x ∈ F.live a := by
  induction b,le using Nat.le_induction with
  | base => exact h
  | succ b le ih => exact ih (F.old h (born.trans le))

/-- Once a parent loses its edge it cannot supply another batch of new
neighbors. All late children of a given parent therefore lie in a single
finite stage, even without a uniform bound on a stage's size. -/
theorem finite_neighbors_after_stability (T K : Nat) (cap : ∀ x, F.depth x ≤ K)
    (replace : ∀ t ≥ T, ∀ x ∈ F.live (t+1), F.born x = t+1 →
      F.parent x ∈ F.live t ∧ F.parent x ∉ F.live (t+1)) :
    {x | ∃ t, x ∈ F.live t}.Finite := by
  classical
  let seen := {x | ∃ t, x ∈ F.live t}
  let early := ⋃ t ∈ Finset.range (T+1), (F.live t : Set X)
  have fe : early.Finite := (Finset.range (T+1)).finite_toSet.biUnion (fun i _ => (F.live i).finite_toSet)
  have first {x} (h : x ∈ seen) : x ∈ F.live (F.born x) := by
    obtain ⟨t,ht⟩ := h; exact F.roll_back (F.present ht) (le_refl _) ht
  have earlyMem {x} (h : x ∈ seen) (e : F.born x ≤ T) : x ∈ early :=
    Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),first h⟩⟩
  let kids (p : X) := {x | x ∈ seen ∧ T < F.born x ∧ F.parent x = p}
  have retired {p x} (h : x ∈ kids p) :
      p ∈ F.live (F.born x-1) ∧ p ∉ F.live (F.born x) := by
    obtain ⟨hx,late,rfl⟩ := h
    obtain ⟨t,eqn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : F.born x ≠ 0)
    have p := replace t (by omega) x (by simpa only [eqn] using first hx) eqn
    simpa [eqn] using p
  have same {p x y} (hx : x ∈ kids p) (hy : y ∈ kids p) : ¬ F.born x < F.born y := by
    intro lt
    have h := retired hx
    exact h.2 (F.roll_back (by omega) ((F.present h.1).trans (Nat.sub_le ..)) (retired hy).1)
  have fk (p) : (kids p).Finite := by
    by_cases h : (kids p).Nonempty
    · obtain ⟨x,hx⟩ := h
      apply (F.live (F.born x)).finite_toSet.subset
      intro y hy
      have e : F.born y = F.born x := le_antisymm (Nat.le_of_not_lt (same hx hy)) (Nat.le_of_not_lt (same hy hx))
      exact e ▸ first hy.1
    · rw [Set.not_nonempty_iff_eq_empty.mp h]; exact Set.finite_empty
  have layer (k) : {x | x ∈ seen ∧ F.depth x ≤ k}.Finite := by
    induction k with
    | zero =>
      apply fe.subset; rintro x ⟨h,d⟩; apply earlyMem h
      by_contra! late; have := F.weaker x (by omega); omega
    | succ k ih =>
      apply (fe.union (ih.biUnion (fun p _ => fk p))).subset
      rintro x ⟨h,d⟩; by_cases e : F.born x ≤ T
      · exact Or.inl (earlyMem h e)
      · have late : x ∈ kids (F.parent x) := ⟨h,by omega,rfl⟩
        have hd := F.weaker x (by omega)
        exact Or.inr (Set.mem_iUnion.mpr ⟨F.parent x,Set.mem_iUnion.mpr
          ⟨⟨⟨_,(retired late).1⟩,by omega⟩,late⟩⟩)
  exact (layer K).subset (fun x h => ⟨h,cap x⟩)

end NeighborHistory

/-- Final contradiction of 9.6 for actual constraint scopes. Consecutive
unfragmented instances share an organism. Bounded depth and the genealogy
conditions then force the whole set of occurring organisms to be finite. -/
theorem finite_connected_cover_history {X : Type} (H : CoverHistory X) (K : Nat) (cap : ∀ x, H.depth x ≤ K)
    {V J : Nat → Type} (net : ∀ t, J t → Table (V t) A) (tag : ∀ t, V t → X)
    (connected : ∀ t, ¬ Fragmented (net t)) (edges : ∀ t r i j,
      H.friend (tag t ((net t r).scope i)) (tag t ((net t r).scope j)))
    (overlap : ∀ t, ∃ u v, Occurs (net t) u ∧ Occurs (net (t+1)) v ∧ tag t u = tag (t+1) v)
    (all : ∀ x, ∃ t v, Occurs (net t) v ∧ tag t v = x) : Finite X := by
  have inside (t) {u v} (p : Walk (net t) u v) : H.Chain K (tag t u) (tag t v) := by
    induction p with
    | nil => exact .here
    | step r i j _ ih => exact ih.step (edges t r i j) (cap _) (cap _)
  obtain ⟨u,_,occ,_,_⟩ := overlap 0
  let a := tag 0 u
  have reach (t) (v) (hv : Occurs (net t) v) : H.Chain K a (tag t v) := by
    induction t with
    | zero => exact inside 0 (walk_of_not_fragmented (connected 0) occ hv).some
    | succ t ih =>
      obtain ⟨b,c,hb,hc,e⟩ := overlap t
      exact (show H.Chain K a (tag (t+1) c) from e ▸ ih b hb).join
        (inside _ (walk_of_not_fragmented (connected _) hc hv).some)
  apply Set.finite_univ_iff.mp
  apply (H.component_finite K a).subset
  intro x _; obtain ⟨t,v,hv,rfl⟩ := all x
  exact ⟨reach t v hv,cap _⟩

end ZhukCSP
