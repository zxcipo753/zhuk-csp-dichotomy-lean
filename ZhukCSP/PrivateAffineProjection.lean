import ZhukCSP.NonsingletonRankBudget

namespace ZhukCSP.PrivateAffineProjection

abbrev Plane := ZMod 2 × ZMod 2
abbrev Site := Option Bool

/-- The exposed vector and the first private vector agree on their first
component. The other private vector is free. -/
def rows : Set (Site → Plane) := {s | (s (some false)).1 = (s none).1}

theorem rows_heap_closed : HeapClosed rows := by
  intro x hx y hy z hz
  change (x (some false)).1 - (y (some false)).1 + (z (some false)).1 =
    (x none).1 - (y none).1 + (z none).1
  rw [show (x (some false)).1 = _ from hx,show (y (some false)).1 = _ from hy,show (z (some false)).1 = _ from hz]

def row (x u t : Plane) : Site → Plane
  | none => x
  | some false => u
  | some true => t

noncomputable def pinned : Domains Site Plane := by
  classical exact Finset.univ.filter (fun p => ∃ s ∈ rows, s none = 0 ∧ s p.1 = p.2)

def line : Finset Plane := Finset.univ.filter (fun u => u.1 = 0)

theorem pinned_mem (i : Site) (a : Plane) :
    (i,a) ∈ pinned ↔ ∃ s ∈ rows, s none = 0 ∧ s i = a := by classical simp [pinned]

theorem raw_pinned (i : Site) : rawDomain pinned i =
    (match i with | none => {0} | some false => line | some true => Finset.univ) := by
  classical
  ext a
  rw [mem_rawDomain,pinned_mem]
  cases i with
  | none =>
    exact ⟨fun ⟨_,_,hx,ha⟩ => Finset.mem_singleton.mpr (ha.symm.trans hx),
      fun h => ⟨row 0 0 0,rfl,rfl,(Finset.mem_singleton.mp h).symm⟩⟩
  | some t => cases t with
    | false =>
      constructor
      · rintro ⟨s,h,h0,rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans (congrArg Prod.fst h0)⟩
      · intro ha
        exact ⟨row 0 a 0,(Finset.mem_filter.mp ha).2,rfl,rfl⟩
    | true => exact ⟨fun _ => Finset.mem_univ _,fun _ => ⟨row 0 0 a,rfl,rfl,rfl⟩⟩

theorem line_nontrivial_proper : 1 < line.card ∧ line ≠ Finset.univ := by
  refine ⟨Finset.one_lt_card.mpr ⟨(0,0),by simp [line],(0,1),by simp [line],by simp⟩,?_⟩
  intro eqn
  have h : ((1,0) : Plane) ∈ line := eqn.symm ▸ Finset.mem_univ _
  simp [line] at h

private theorem shape_membership [Fintype V] [Fintype A] (D : Domains V A) (Q : Finset A) :
    Q ∈ domainShapes D ↔ ∃ v, rawDomain D v = Q := by
  classical simp [domainShapes,rawDomain]

/-- The true projected domains include both the old plane and a proper
line. Even after removing singleton shapes their rank is strictly larger
than the starting rank of the three identical domains. -/
theorem nonsingleton_projection_rank_grows :
    shapeRank (domainShapes (Finset.univ : Domains Site Plane)) <
      shapeRank ((domainShapes pinned).filter (fun Q => 1 < Q.card)) := by
  classical
  have raw (v : Site) : rawDomain (Finset.univ : Domains Site Plane) v = Finset.univ := by
    ext a; simp [rawDomain]
  have old : domainShapes (Finset.univ : Domains Site Plane) = {Finset.univ} := by
    ext Q; constructor
    · rintro h
      obtain ⟨v,e⟩ := (shape_membership _ _).mp h
      exact Finset.mem_singleton.mpr (e.symm.trans (raw v))
    · intro h; obtain rfl := Finset.mem_singleton.mp h
      exact (shape_membership _ _).mpr ⟨none,raw none⟩
  have mem (v : Site) : rawDomain pinned v ∈ domainShapes pinned := (shape_membership _ _).mpr ⟨v,rfl⟩
  obtain ⟨large,neq⟩ := line_nontrivial_proper
  have keep : insert line {Finset.univ} ⊆ (domainShapes pinned).filter (fun Q => 1 < Q.card) := by
    intro Q h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Finset.mem_filter.mpr ⟨(show rawDomain pinned (some false) = line from raw_pinned _) ▸ mem (some false),large⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_filter.mpr ⟨(show rawDomain pinned (some true) = Finset.univ from raw_pinned _) ▸ mem (some true),large.trans_le (Finset.card_le_univ line)⟩
  rw [old]
  apply lt_of_lt_of_le _ (shapeRank_mono keep)
  have off : line ∉ ({Finset.univ} : Finset (Finset Plane)) := by simpa using neq
  unfold shapeRank
  rw [Finset.sum_insert off]
  exact Nat.lt_add_of_pos_left (Nat.pow_pos (Nat.zero_lt_succ _))

end ZhukCSP.PrivateAffineProjection
