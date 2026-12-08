import ZhukCSP.Dispatch
import ZhukCSP.AffineDecision
import ZhukCSP.CycleClosure

namespace ZhukCSP.Search

abbrev State (n d : Nat) := Domains (Fin n) (Fin d)
abbrev Input (n d : Nat) := List (Table (Fin n) (Fin d))
abbrev Sat (qs : Input n d) (D : State n d) := ∃ s, NetworkSolution (listNetwork qs) D s

structure Move (n d : Nat) where
  var : Fin n
  keep : Finset (Fin d)
  kind : Option CutKind

def fibre (D : State n d) (v : Fin n) := Finset.univ.filter (fun a => (v,a) ∈ D)

def side (D : State n d) (c : Move n d) (b : Bool) :=
  D.filter (fun q => q.1 ≠ c.var ∨ decide (q.2 ∈ c.keep) = b)

theorem side_solution_iff (qs : Input n d) (D : State n d) (c : Move n d) (b : Bool) (s) :
    NetworkSolution (listNetwork qs) (side D c b) s ↔
      NetworkSolution (listNetwork qs) D s ∧ decide (s c.var ∈ c.keep) = b := by
  constructor
  · intro h
    exact ⟨⟨fun v => (Finset.mem_filter.mp (h.1 v)).1,h.2⟩,
      (Finset.mem_filter.mp (h.1 c.var)).2.resolve_left (fun f => f rfl)⟩
  · rintro ⟨h,hb⟩
    refine ⟨fun v => Finset.mem_filter.mpr ⟨h.1 v,?_⟩,h.2⟩
    by_cases e : v = c.var
    · exact Or.inr (e.symm ▸ hb)
    · exact Or.inl e

theorem split_sat (qs : Input n d) (D : State n d) (c : Move n d) :
    Sat qs D ↔ Sat qs (side D c true) ∨ Sat qs (side D c false) := by
  constructor
  · rintro ⟨s,h⟩; cases e : decide (s c.var ∈ c.keep) with
    | false => exact Or.inr ⟨s,(side_solution_iff ..).mpr ⟨h,e⟩⟩
    | true => exact Or.inl ⟨s,(side_solution_iff ..).mpr ⟨h,e⟩⟩
  · rintro (⟨s,h⟩ | ⟨s,h⟩) <;> exact ⟨s,((side_solution_iff ..).mp h).1⟩

def Movable (D : State n d) (c : Move n d) :=
  (∃ a, (c.var,a) ∈ D ∧ a ∈ c.keep) ∧ ∃ a, (c.var,a) ∈ D ∧ a ∉ c.keep

instance (D : State n d) (c : Move n d) : Decidable (Movable D c) := by unfold Movable; infer_instance

theorem side_card_lt (D : State n d) (c : Move n d) (h : Movable D c) (b : Bool) :
    (side D c b).card < D.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,fun eqn => ?_⟩
  cases b with
  | false =>
    obtain ⟨a,ha,hc⟩ := h.1
    have bad := (Finset.mem_filter.mp (show (c.var,a) ∈ side D c false from eqn.symm ▸ ha)).2
    simp [hc] at bad
  | true =>
    obtain ⟨a,ha,hc⟩ := h.2
    have bad := (Finset.mem_filter.mp (show (c.var,a) ∈ side D c true from eqn.symm ▸ ha)).2
    simp [hc] at bad

abbrev Catalog (n d : Nat) := Fin n → Finset (Fin d) → Option (DomainCut (Fin d))

def proposals (catalog : Catalog n d) (D : State n d) : List (Move n d) :=
  (List.finRange n).filterMap (fun v => (catalog v (fibre D v)).map (fun c => ⟨v,c.keep,some c.kind⟩))

def singles (n d : Nat) : List (Move n d) :=
  (List.finRange n).flatMap (fun v => (List.finRange d).map (fun a => ⟨v,{a},none⟩))

def select (D : State n d) : List (Move n d) → Option {c // Movable D c}
  | [] => none
  | c :: rest => if h : Movable D c then some ⟨c,h⟩ else select D rest

theorem select_none (D : State n d) (l : List (Move n d)) (h : select D l = none) :
    ∀ c ∈ l, ¬ Movable D c := by
  induction l with
  | nil => simp
  | cons c l ih =>
    by_cases live : Movable D c
    · simp [select,live] at h
    · intro x hx; rcases List.mem_cons.mp hx with rfl | mem
      · exact live
      · exact ih (by simpa [select,live] using h) x mem

def locallyInhabited (qs : Input n d) (D : State n d) : Bool :=
  decide (∀ v : Fin n, ∃ a, (v,a) ∈ D) && qs.all (fun q => decide (∃ t, q.Valid D t))

theorem local_of_solution {qs : Input n d} {D : State n d} (sat : Sat qs D) : locallyInhabited qs D = true := by
  obtain ⟨s,hd,hs⟩ := sat
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (fun v => ⟨s v,hd v⟩),List.all_eq_true.mpr (fun q hq => ?_)⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hq
  exact decide_eq_true ⟨_,hs i,fun _ => hd _,fun _ _ e => congrArg s e⟩

theorem singleton_leaf (qs : Input n d) (D : State n d) (no : ∀ c ∈ singles n d, ¬ Movable D c)
    (good : locallyInhabited qs D = true) : Sat qs D := by
  obtain ⟨hd,hr⟩ := Bool.and_eq_true_iff.mp good
  choose s hs using of_decide_eq_true hd
  have unique (v a) (ha : (v,a) ∈ D) : s v = a := by
    by_contra ne
    let c : Move n d := ⟨v,{s v},none⟩
    have mem : c ∈ singles n d := List.mem_flatMap.mpr
      ⟨v,List.mem_finRange _,List.mem_map.mpr ⟨s v,List.mem_finRange _,rfl⟩⟩
    exact no c mem ⟨⟨s v,hs _,Finset.mem_singleton_self _⟩,⟨a,ha,fun h => ne (Finset.mem_singleton.mp h).symm⟩⟩
  refine ⟨s,hs,fun i => ?_⟩
  obtain ⟨t,ht⟩ := of_decide_eq_true (List.all_eq_true.mp hr _ (List.get_mem qs i))
  have h : s ∘ (qs.get i).scope = t := funext (fun j => unique _ _ (ht.2.1 j))
  change s ∘ (qs.get i).scope ∈ (qs.get i).rows
  rw [h]; exact ht.1

end ZhukCSP.Search
