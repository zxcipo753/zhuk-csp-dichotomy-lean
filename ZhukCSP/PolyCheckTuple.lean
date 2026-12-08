import ZhukCSP.PolyComponents
import ZhukCSP.PolyPinDescent

namespace ZhukCSP.PolyCheckTuple

open Search PolyComponents PolyIrreducibility

abbrev Mask (n d : Nat) := Fin n → Fin d → Bool

def pinned (D : State n d) (allow : Mask n d) := D.filter (fun z => allow z.1 z.2)

def active (qs : Input n d) (v : Fin n) : Bool :=
  decide (∃ (r : Fin qs.length) (i : Fin (qs.get r).arity), (qs.get r).scope i = v)

theorem active_iff (qs : Input n d) (v) : active qs v = true ↔ Occurs (listNetwork qs) v := by
  unfold active Occurs; exact decide_eq_true_iff

def idleValue (D : State n d) (v : Fin n) :=
  (List.finRange d).find? (fun a => decide ((v,a) ∈ D))

def part (qs : Input n d) (D : State n d) (allow : Mask n d) (root : Fin n × Fin d) :=
  let X := (outside qs D root).1
  let E := pinned D allow
  E.filter (fun z => if active qs z.1 then z ∉ X else idleValue E z.1 = some z.2)

/-- The component split is computed in the original network. Unary pins
intersect those components. At idle variables a single allowed value suffices. -/
def check (sub : Subsolver n d) (qs : Input n d) (D : State n d) (allow : Mask n d) (u : Fin n) :=
  (List.finRange d).any (fun a => decide ((u,a) ∈ D) && sub qs (part qs D allow (u,a)))

theorem check_iff {sub : Subsolver n d} {qs : Input n d} {D : State n d} (allow : Mask n d) (u)
    (nf : ¬ Fragmented (listNetwork qs)) (ou : Occurs (listNetwork qs) u)
    (correct : ∀ a, (u,a) ∈ D → (sub qs (part qs D allow (u,a)) = true ↔ Sat qs (part qs D allow (u,a)))) :
    check sub qs D allow u = true ↔ Sat qs (pinned D allow) := by
  rw [check,List.any_eq_true]
  constructor
  · rintro ⟨a,_,hit⟩
    obtain ⟨hd,yes⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨s,hs,ht⟩ := (correct _ (of_decide_eq_true hd)).mp yes
    exact ⟨s,fun v => (Finset.mem_filter.mp (hs v)).1,ht⟩
  · rintro ⟨s,hs,ht⟩
    let E := pinned D allow
    have old : NetworkSolution (listNetwork qs) D s := ⟨fun v => (Finset.mem_filter.mp (hs v)).1,ht⟩
    refine ⟨s u,List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨decide_eq_true (old.1 u),(correct _ (old.1 u)).mpr ?_⟩⟩
    have idle v : ∃ a, idleValue E v = some a ∧ (v,a) ∈ E := by
      cases e : idleValue E v with
      | none =>
        have miss := List.find?_eq_none.mp e (s v) (List.mem_finRange _)
        simp at miss; exact (miss (hs v)).elim
      | some a =>
        exact ⟨a,rfl,of_decide_eq_true (show decide ((v,a) ∈ E) = true from
          List.find?_some (p := fun a => decide ((v,a) ∈ E)) e)⟩
    choose a ha hd using idle
    let y v := if active qs v then s v else a v
    refine ⟨y,fun v => ?_,fun r => ?_⟩
    · by_cases h : active qs v = true
      · have ov : Occurs (listNetwork qs) v := (active_iff ..).mp h
        let p := (walk_of_not_fragmented nf ou ov).some
        have reach := (outside_spec (old.1 u) (old.1 v)).mpr ⟨p,p.solution_connects old⟩
        rw [show y v = s v from ite_eq_left h]
        exact Finset.mem_filter.mpr ⟨hs v,by simpa only [h,ite_true] using reach⟩
      · rw [show y v = a v from ite_eq_right h]
        refine Finset.mem_filter.mpr ⟨hd v,?_⟩
        change (if active qs v then _ else idleValue E v = some (a v))
        rw [ite_eq_right h]; exact ha v
    · have eqn : y ∘ (qs.get r).scope = s ∘ (qs.get r).scope :=
        funext fun i => ite_eq_left ((active_iff ..).mpr (show Occurs (listNetwork qs) _ from ⟨r,i,rfl⟩))
      exact (congrArg (fun t => t ∈ (qs.get r).rows) eqn).mpr (ht r)

theorem component_calls (d : Nat) : (List.finRange d).length = d := List.length_finRange

theorem part_smaller {qs : Input n d} {D : State n d} (allow : Mask n d) {u a} (ha : (u,a) ∈ D)
    (nf : ¬ Fragmented (listNetwork qs))
    (nl : ¬ InstanceLinked (listNetwork qs) D) (one : OneConsistent (listNetwork qs) D)
    {k} (large : 1 < k) (cap : ∀ v, (fibre D v).card ≤ k) (v) :
    (fibre (part qs D allow (u,a)) v).card < k := by
  let F := part qs D allow (u,a)
  have data b (h : b ∈ fibre F v) := Finset.mem_filter.mp (Finset.mem_filter.mp h).2
  have sub : fibre F v ⊆ fibre D v := fun b hb => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_filter.mp (data b hb).1).1⟩
  by_cases av : active qs v = true
  · apply lt_of_lt_of_le _ (cap v); apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eqn => nl ?_⟩
    have reach b (hb : (v,b) ∈ D) : ConnectedValues (listNetwork qs) D (u,a) (v,b) := by
      have h := (data b (eqn.ge (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩))).2
      apply (outside_spec ha hb).mp
      simpa only [av,ite_true] using h
    intro t ot x y hx hy
    let p := (walk_of_not_fragmented nf ot (show Occurs (listNetwork qs) v from (active_iff ..).mp av)).some
    obtain ⟨b,hb⟩ := p.supports_forward one hx
    obtain ⟨c,hc⟩ := p.supports_forward one hy
    obtain ⟨s,hs⟩ := reach b (Walk.end_mem hb)
    obtain ⟨z,hz⟩ := reach c (Walk.end_mem hc)
    exact connectedValues_trans (b := (v,b)) ⟨p,hb⟩ (connectedValues_trans (b := (u,a))
      ⟨s.reverse,s.connects_reverse hs⟩ (connectedValues_trans (b := (v,c)) ⟨z,hz⟩ ⟨p.reverse,p.connects_reverse hc⟩))
  · apply lt_of_le_of_lt (Finset.card_le_one.mpr ?_) large
    intro b hb c hc
    have uniq z (h : z ∈ fibre F v) : idleValue (pinned D allow) v = some z := by
      have g := (data z h).2
      change (if active qs v then _ else _) at g
      rwa [ite_eq_right av] at g
    exact Option.some.inj ((uniq _ hb).symm.trans (uniq _ hc))

end ZhukCSP.PolyCheckTuple
