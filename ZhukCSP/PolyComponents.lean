import ZhukCSP.PolyIrreducibilityPass

namespace ZhukCSP.PolyComponents

open Search

def Edge (qs : Input n d) (D : State n d) (p q : Fin n × Fin d) := ∃ r i j t,
  (listNetwork qs r).Valid D t ∧ ((listNetwork qs r).scope i,t i) = p ∧
  ((listNetwork qs r).scope j,t j) = q

instance (qs : Input n d) (D : State n d) (p q) : Decidable (Edge qs D p q) := by
  unfold Edge; infer_instance

theorem Edge.connects {qs : Input n d} {D : State n d} {p q} (h : Edge qs D p q) :
    ConnectedValues (listNetwork qs) D p q := by
  obtain ⟨r,i,j,t,ht,rfl,rfl⟩ := h
  exact ⟨Walk.step (net := listNetwork qs) r i j (.nil _),t,ht,⟨rfl,ht.2.1 i⟩,rfl⟩

def step (qs : Input n d) (D X : State n d) :=
  X.filter (fun q => ∀ p ∈ D, p ∉ X → ¬ Edge qs D p q)

def outside (qs : Input n d) (D : State n d) (p : Fin n × Fin d) :=
  FiniteDescent.run (fun X => (step qs D X,1)) (fun _ => Finset.filter_subset ..) (D.erase p)

theorem outside_spec {qs : Input n d} {D : State n d} {p q} (hp : p ∈ D) (hq : q ∈ D) :
    q ∉ (outside qs D p).1 ↔ ConnectedValues (listNetwork qs) D p q := by
  let F := fun X => (step qs D X,1)
  have sub (X) : (F X).1 ⊆ X := Finset.filter_subset ..
  let X := (outside qs D p).1
  have fix : step qs D X = X := FiniteDescent.fixed F sub (D.erase p)
  have root : p ∉ X := fun h => Finset.notMem_erase _ _ (FiniteDescent.subset F sub _ h)
  constructor
  · have prop := FiniteDescent.invariant F sub
      (fun T => ∀ z ∈ D, z ∉ T → ConnectedValues (listNetwork qs) D p z) (by
        intro T ih z hz miss
        by_cases old : z ∈ T
        · have someEdge : ¬ ∀ a ∈ D, a ∉ T → ¬ Edge qs D a z :=
            fun h => miss (Finset.mem_filter.mpr ⟨old,h⟩)
          push Not at someEdge
          obtain ⟨a,ha,hT,edge⟩ := someEdge
          exact connectedValues_trans (ih a ha hT) edge.connects
        · exact ih _ hz old) (D.erase p) (by
          rintro z hz miss; have eqn : z = p := by simpa [hz] using miss
          subst z; exact ⟨.nil _,rfl,hp⟩)
    exact prop q hq
  · obtain ⟨u,a⟩ := p; obtain ⟨v,b⟩ := q
    change (∃ walk : Walk (listNetwork qs) u v, walk.Connects D a b) → (v,b) ∉ X
    rintro ⟨walk,h⟩
    induction walk generalizing b with
    | nil => exact h.1 ▸ root
    | step r i j walk ih =>
      obtain ⟨t,ht,hc,rfl⟩ := h
      intro hz
      have blocked := (Finset.mem_filter.mp (fix.symm ▸ hz)).2
      exact blocked _ (ht.2.1 i) (ih _ (ht.2.1 i) hc) ⟨r,i,j,t,ht,rfl,rfl⟩

theorem outside_bound (qs : Input n d) (D : State n d) (p) :
    (outside qs D p).2 ≤ n*d+1 := by
  have card : D.card ≤ n*d := by simpa using D.card_le_univ
  have h := FiniteDescent.cost_le (fun X => (step qs D X,1)) (fun _ => Finset.filter_subset ..)
    (D.erase p) 1 (fun _ _ => le_refl _)
  have le := (Finset.card_le_card (Finset.erase_subset p D)).trans card
  exact h.trans (by omega)

end ZhukCSP.PolyComponents
