import ZhukCSP.SafeReduction

namespace ZhukCSP

/-- A sequence of binary constraint tables. The vertices at its two ends may
coincide. Values beyond the length used in a traversal are immaterial. -/
structure EdgeSequence (net : J → Table V A) where
  vertex : Nat → V
  edge : Nat → J
  src : (i : Nat) → Fin (net (edge i)).arity
  dst : (i : Nat) → Fin (net (edge i)).arity
  src_eq : ∀ i, (net (edge i)).scope (src i) = vertex i
  dst_eq : ∀ i, (net (edge i)).scope (dst i) = vertex (i+1)
  binary : ∀ i j, j = src i ∨ j = dst i

def EdgeSequence.walk {net : J → Table V A} (q : EdgeSequence net) :
    (n : Nat) → Walk net (q.vertex 0) (q.vertex n)
  | 0 => .nil _
  | n+1 => (q.dst_eq n) ▸ Walk.step (q.edge n) (q.src n) (q.dst n) ((q.src_eq n).symm ▸ q.walk n)

private theorem connects_cast {net : J → Table V A} {D : Domains V A} {u v z : V}
    (e : v = z) (p : Walk net u v) (a b : A) :
    (e ▸ p : Walk net u z).Connects D a b ↔ p.Connects D a b := by subst z; rfl

theorem EdgeSequence.lift {net : J → Table V A} (q : EdgeSequence net) (D : Domains V A)
    (n : Nat) {a b} (h : (q.walk n).Connects D a b) :
    ∃ s : Nat → A, s 0 = a ∧ s n = b ∧ (∀ i ≤ n, (q.vertex i,s i) ∈ D) ∧
      ∀ i < n, ∃ t, (net (q.edge i)).Valid D t ∧ t (q.src i) = s i ∧ t (q.dst i) = s (i+1) := by
  induction n generalizing b with
  | zero => exact ⟨fun _ => a,rfl,h.1,by simpa using h.2,by simp⟩
  | succ n ih =>
    rw [walk,connects_cast] at h
    obtain ⟨t,ht,hp,hb⟩ := h
    obtain ⟨s,h0,hn,hd,hs⟩ := ih ((connects_cast ..).mp hp)
    let s' (i : Nat) := if i = n+1 then b else s i
    have same {i} (hi : i ≤ n) : s' i = s i := ite_eq_right (by omega)
    refine ⟨s',by rw [same (Nat.zero_le n),h0],ite_eq_left rfl,?_,?_⟩
    · intro i hi
      by_cases he : i = n+1
      · subst i
        have hdom := ht.2.1 (q.dst n)
        rwa [q.dst_eq,hb,← show s' (n+1) = b from ite_eq_left rfl] at hdom
      · rw [same (by omega)]; exact hd _ (by omega)
    · intro i hi
      by_cases he : i = n
      · subst i; exact ⟨t,ht,(same (le_refl _)).symm ▸ hn.symm,by simpa [s'] using hb⟩
      · obtain ⟨v,hv,hu,he'⟩ := hs i (by omega)
        exact ⟨v,hv,hu.trans (same (by omega)).symm,he'.trans (same (by omega)).symm⟩

/-- A simple cyclic traversal visits every constraint and repeats only its endpoint.
Cycle consistency extends any value of its initial vertex to a whole solution.
Variables outside the traversal need only have nonempty domains. -/
theorem cycle_value_extends {net : J → Table V A} {D : Domains V A} (q : EdgeSequence net)
    (n : Nat) (loop : q.vertex n = q.vertex 0)
    (simple : ∀ i ≤ n, ∀ j ≤ n, q.vertex i = q.vertex j →
      i = j ∨ (i = 0 ∧ j = n) ∨ (i = n ∧ j = 0))
    (covers : ∀ r, ∃ i < n, q.edge i = r) (nonempty : ∀ v, ∃ b, (v,b) ∈ D)
    (cc : CycleConsistent net D) {a : A} (ha : (q.vertex 0,a) ∈ D) :
    ∃ s, NetworkSolution net D s ∧ s (q.vertex 0) = a := by
  classical
  let path := Eq.rec (motive := fun z _ => Walk net (q.vertex 0) z) (q.walk n) loop
  have h := cc.2 _ _ ha path
  obtain ⟨z,h0,hn,hD,hrows⟩ := q.lift D n ((connects_cast loop _ _ _).mp h)
  have agree (i j) (hi : i ≤ n) (hj : j ≤ n) (e : q.vertex i = q.vertex j) : z i = z j := by
    rcases simple i hi j hj e with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact h0.trans hn.symm
    · exact hn.trans h0.symm
  let visit (v : V) := ∃ i ≤ n, q.vertex i = v
  let s (v : V) := if h : visit v then z h.choose else (nonempty v).choose
  have val (i) (hi : i ≤ n) : s (q.vertex i) = z i := by
    have hv : visit (q.vertex i) := ⟨i,hi,rfl⟩
    rw [show s (q.vertex i) = z hv.choose from dite_eq_left hv]
    exact agree _ _ hv.choose_spec.1 hi hv.choose_spec.2
  refine ⟨s,⟨?_,?_⟩,(val 0 (Nat.zero_le _)).trans h0⟩
  · intro v; by_cases hv : visit v
    · obtain ⟨i,hi,rfl⟩ := hv; rw [val i hi]; exact hD i hi
    · rw [show s v = _ from dite_eq_right hv]; exact (nonempty v).choose_spec
  · intro r; obtain ⟨i,hi,rfl⟩ := covers r
    obtain ⟨t,ht,hs,he⟩ := hrows i hi
    have eqn : s ∘ (net (q.edge i)).scope = t := by
      funext j; rcases q.binary i j with e | e <;> subst j
      · exact (congrArg s (q.src_eq i)).trans ((val i (by omega)).trans hs.symm)
      · exact (congrArg s (q.dst_eq i)).trans ((val (i+1) (by omega)).trans he.symm)
    change s ∘ (net (q.edge i)).scope ∈ _; rw [eqn]; exact ht.1

theorem safe_cycle_restriction {net : J → Table V A} {D : Domains V A} (q : EdgeSequence net)
    (n : Nat) (loop : q.vertex n = q.vertex 0)
    (simple : ∀ i ≤ n, ∀ j ≤ n, q.vertex i = q.vertex j →
      i = j ∨ (i = 0 ∧ j = n) ∨ (i = n ∧ j = 0))
    (covers : ∀ r, ∃ i < n, q.edge i = r) (cc : CycleConsistent net D)
    (C : Set A) (hn : ∃ a ∈ C, (q.vertex 0,a) ∈ D) :
    (∃ s, NetworkSolution net (restrictDomains D (fun v => {a | v = q.vertex 0 → a ∈ C})) s) ↔
      ∃ s, NetworkSolution net D s := by
  constructor
  · rintro ⟨s,h⟩; exact ⟨s,((restrict_solution_iff _ _).mp h).1⟩
  · rintro ⟨s,h⟩; obtain ⟨a,hc,hd⟩ := hn
    obtain ⟨t,ht,he⟩ := cycle_value_extends q n loop simple covers (fun v => ⟨s v,h.1 v⟩) cc hd
    exact ⟨t,(restrict_solution_iff _ _).mpr ⟨ht,by intro v hv; subst v; rwa [he]⟩⟩

end ZhukCSP
