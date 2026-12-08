import ZhukCSP.PolyCheckTuple

namespace ZhukCSP.PolyNonlinked

open Search PolyComponents PolyCheckTuple

/-- All active variables are reachable from this root in the variable
graph, while two values at the root lie in different value components. -/
def canSplit (qs : Input n d) (D : State n d) (u : Fin n) : Bool :=
  active qs u && decide (∃ a, (u,a) ∈ D ∧
    let X := (outside qs D (u,a)).1
    (∃ b, (u,b) ∈ D ∧ (u,b) ∈ X) ∧
    ∀ v, active qs v = true → ∃ b, (v,b) ∈ D ∧ (v,b) ∉ X)

theorem split_spec {qs : Input n d} {D : State n d} {u} (ok : canSplit qs D u = true) :
    Occurs (listNetwork qs) u ∧ ¬ Fragmented (listNetwork qs) ∧ ¬ InstanceLinked (listNetwork qs) D := by
  obtain ⟨ou,h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,ha,⟨b,hb,miss⟩,all⟩ := of_decide_eq_true h
  have root := (active_iff ..).mp ou
  refine ⟨root,?_,fun linked => (outside_spec ha hb).mpr (linked u root _ _ ha hb) miss⟩
  rintro ⟨U,⟨x,hx,ox⟩,⟨y,hy,oy⟩,partition⟩
  have same {s t} (p : Walk (listNetwork qs) s t) : s ∈ U ↔ t ∈ U := by
    induction p with
    | nil => rfl
    | step r i j _ ih =>
      apply ih.trans
      rcases partition r with inside | out
      · exact ⟨fun _ => inside j,fun _ => inside i⟩
      · exact ⟨fun z => (out i z).elim,fun z => (out j z).elim⟩
  have path (v) (ov : Occurs (listNetwork qs) v) : u ∈ U ↔ v ∈ U := by
    obtain ⟨z,hz,hout⟩ := all v ((active_iff ..).mpr ov)
    obtain ⟨p,_⟩ := (outside_spec ha hz).mp hout
    exact same p
  exact hy ((path y oy).mp ((path x ox).mpr hx))

/-- Propagate unresolved subcalls, but accept a solution in any component.
The disjoint components are those of the network before the unary pins. -/
def solve (sub : Input n d → State n d → Option Bool) (qs : Input n d) (D : State n d)
    (allow : Mask n d) : Option Bool := do
  let u ← (List.finRange n).find? (canSplit qs D)
  let trial a := sub qs (part qs D allow (u,a))
  let vals := (List.finRange d).filter (fun a => decide ((u,a) ∈ D))
  if vals.any (fun a => trial a == some true) then return true
  if vals.all (fun a => trial a == some false) then return false
  none

theorem solve_correct {sub : Input n d → State n d → Option Bool}
    (correct : ∀ qs D b, sub qs D = some b → (b = true ↔ Sat qs D))
    {qs D} (allow : Mask n d) {answer} (h : solve sub qs D allow = some answer) :
    answer = true ↔ Sat qs (pinned D allow) := by
  classical
  unfold solve at h
  cases root : (List.finRange n).find? (canSplit qs D) with
  | none => simp [root] at h
  | some u =>
    obtain ⟨ou,nf,_⟩ := split_spec (List.find?_some root)
    let trial a := sub qs (part qs D allow (u,a))
    let vals := (List.finRange d).filter (fun a => decide ((u,a) ∈ D))
    have mem a : a ∈ vals ↔ (u,a) ∈ D := by simp [vals]
    let truth : PolyIrreducibility.Subsolver n d := fun Q F => decide (Sat Q F)
    have ref := check_iff (D := D) (sub := truth) allow u nf ou (fun _ _ => decide_eq_true_iff)
    rw [check,List.any_eq_true] at ref
    simp only [root] at h
    change (if vals.any (fun a => trial a == some true) then some true else
      if vals.all (fun a => trial a == some false) then some false else none) = some answer at h
    split at h
    next yes =>
      obtain ⟨a,ha,e⟩ := List.any_eq_true.mp yes
      have sat := (correct _ _ true (beq_iff_eq.mp e)).mp rfl
      cases h
      exact ⟨fun _ => ref.mp ⟨a,List.mem_finRange _,Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true ((mem _).mp ha),decide_eq_true sat⟩⟩,fun _ => rfl⟩
    next =>
      split at h
      next no =>
        cases h
        refine ⟨by simp,fun sat => ?_⟩
        obtain ⟨a,_,hit⟩ := ref.mpr sat
        obtain ⟨ha,hy⟩ := Bool.and_eq_true_iff.mp hit
        have bad := beq_iff_eq.mp (List.all_eq_true.mp no a ((mem a).mpr (of_decide_eq_true ha)))
        exact (correct _ _ false bad).mpr (of_decide_eq_true hy)
      next => contradiction

end ZhukCSP.PolyNonlinked
