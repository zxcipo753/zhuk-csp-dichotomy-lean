import ZhukCSP.CoverAncestry

namespace ZhukCSP.CoverHistory

variable (H : CoverHistory X)

def component (k : Nat) (x : X) := {y | H.Chain k x y ∧ H.depth y ≤ k}
def neighbors (U : Set X) := ⋃ x ∈ U, {y | H.friend x y}

theorem neighbors_finite {U : Set X} (fin : U.Finite) : (H.neighbors U).Finite :=
  fin.biUnion (fun x _ => H.locallyFinite x)

theorem mem_neighbors {U : Set X} {x y} (h : x ∈ U) (e : H.friend x y) : y ∈ H.neighbors U :=
  Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨h,e⟩⟩

/-- A parent can have only finitely many children reachable inside the next
depth cutoff. The earlier-time retraction separates a late child from its
parent outside the finite two-step neighborhood of the stronger component. -/
theorem reachable_children_finite (k : Nat) (a : X) (finite : (H.component k a).Finite) :
    {y | H.parent y = a ∧ y ∈ H.component (k+1) a}.Finite := by
  let N := H.neighbors (H.neighbors (H.component k a))
  have fin : N.Finite := H.neighbors_finite (H.neighbors_finite finite)
  obtain ⟨T,bound⟩ := (fin.image H.born).bddAbove
  apply (H.stageFinite (max T (H.born a))).subset
  rintro y ⟨par,path,depth⟩
  change H.born y ≤ max T (H.born a)
  by_contra! late
  let t := H.born y-1
  have tt : T ≤ t := by dsimp [t]; omega
  have oldA : H.born a ≤ t := by dsimp [t]; omega
  have now : t < H.born y := by dsimp [t]; omega
  have py : H.past t y = a := (H.past_before_birth (by omega)).trans par
  let U (z : X) := t < H.born z ∧ H.past t z ∈ H.component k a
  have base : U y := by
    refine ⟨now,?_⟩
    have h := H.new_depth now
    rw [py] at h ⊢; exact ⟨.here,by omega⟩
  have stays {z w} (hz : U z) (ed : H.friend z w) (dw : H.depth w ≤ k+1) : U w := by
    have projected := H.past_friend t z w ed
    have newer : t < H.born w := by
      by_contra! old
      rw [H.past_old old] at projected
      have hN : z ∈ N := H.mem_neighbors (H.mem_neighbors hz.2 projected) (H.symm ed)
      have leT := bound (Set.mem_image_of_mem H.born hN)
      exact (Nat.not_lt_of_ge (leT.trans tt)) hz.1
    have h := H.new_depth newer
    have dw' : H.depth (H.past t w) ≤ k := by omega
    exact ⟨newer,hz.2.1.step projected hz.2.2 dw',dw'⟩
  have carry {z} (chain : H.Chain (k+1) y z) : U z := by
    induction chain with
    | here => exact base
    | step _ e _ dz ih => exact stays ih e dz
  exact (Nat.not_lt_of_ge oldA) (carry path.reverse).1

/-- Every component at bounded depth is finite. Parents of late vertices
remain in the component by projecting a connecting path just before birth.
Induction on the child's depth then bounds each generation. -/
theorem component_finite (k : Nat) (x : X) : (H.component k x).Finite := by
  induction k generalizing x with
  | zero =>
    apply (H.stageFinite 0).subset
    rintro y ⟨_,dy⟩
    change H.born y ≤ 0
    by_contra! pos
    have h := H.stronger y pos; omega
  | succ k ih =>
    let C := H.component (k+1) x
    have generation (j : Nat) : {y | y ∈ C ∧ H.depth y ≤ j}.Finite := by
      induction j with
      | zero =>
        apply (H.stageFinite 0).subset
        rintro y ⟨_,dy⟩; change H.born y ≤ 0
        by_contra! pos; have h := H.stronger y pos; omega
      | succ j prev =>
        let Kids (v : X) := {y | H.parent y = v ∧ y ∈ H.component (k+1) v}
        have fs := prev.biUnion (t := Kids) (fun v _ => H.reachable_children_finite k v (ih v))
        apply ((H.stageFinite (H.born x)).union fs).subset
        rintro y ⟨⟨path,dy⟩,dj⟩
        by_cases old : H.born y ≤ H.born x
        · exact Or.inl old
        · have pos : 0 < H.born y := by omega
          have stronger := H.stronger y pos
          have ancestors := path.ancestor (H.born y-1)
          rw [H.past_old (x := x) (by omega),H.past_before_birth pos] at ancestors
          have hp : H.parent y ∈ {z | z ∈ C ∧ H.depth z ≤ j} := ⟨⟨ancestors,by omega⟩,by omega⟩
          exact Or.inr (Set.mem_iUnion.mpr ⟨H.parent y,Set.mem_iUnion.mpr
            ⟨hp,rfl,ancestors.reverse.join path,dy⟩⟩)
    exact (generation (k+1)).subset (fun y hy => ⟨hy,hy.2⟩)

/-- Zhuk 8.29. An infinite history of bounded strength with finite stages
and locally finite friendship has a disconnected finite stage. The witness
is a cut of actual vertices present at that time. -/
theorem disconnected_stage [Infinite X] (K : Nat) (cap : ∀ x, H.depth x ≤ K) :
    ∃ (t : Nat) (U : Set X), (∃ x ∈ U, H.born x ≤ t) ∧ (∃ y ∉ U, H.born y ≤ t) ∧
      ∀ x y, H.born x ≤ t → H.born y ≤ t → x ∈ U → y ∉ U → ¬ H.friend x y := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let U := H.component K x
  have fin := H.component_finite K x
  have missing : ∃ y, y ∉ U := by
    by_contra! full
    exact Set.infinite_univ (fin.subset (fun y _ => full y))
  obtain ⟨y,hy⟩ := missing
  exact ⟨max (H.born x) (H.born y),U,⟨x,⟨.here,cap x⟩,le_max_left ..⟩,
    ⟨y,hy,le_max_right ..⟩,fun a b _ _ ha hb e => hb ⟨ha.1.step e (cap a) (cap b),cap b⟩⟩

end ZhukCSP.CoverHistory
