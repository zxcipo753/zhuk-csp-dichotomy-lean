import ZhukCSP.PolyCrucialSearch
import ZhukCSP.PolyNonlinked

namespace ZhukCSP.PolyWeakening

open Search PolyLaws PolyCheckTuple PolyComponents

theorem single_keeps_other {w : Op (Fin d) m} {D : State n d} (qs : Input n d)
    (r j : Fin qs.length) (ne : j ≠ r) : qs.get j ∈ single w D qs r := by
  unfold single
  by_cases before : j.val < r.val
  · apply List.mem_append_left; apply List.mem_append_left
    have idx : j.val < (qs.take r.val).length := by simp; omega
    simpa only [List.getElem_take,List.get_eq_getElem] using List.getElem_mem (l := qs.take r.val) idx
  · apply List.mem_append_right
    have diff : j.val ≠ r.val := fun eqn => ne (Fin.ext eqn)
    have idx : j.val - (r.val+1) < (qs.drop (r.val+1)).length := by simp; omega
    have mem := List.getElem_mem (l := qs.drop (r.val+1)) idx
    rw [List.getElem_drop] at mem
    simpa only [show r.val+1+(j.val-(r.val+1)) = j.val by omega,List.get_eq_getElem] using mem

/-- If rows live in disjoint variable components, solutions of two different
single-row weakenings can be joined at the same quotient parameter. -/
theorem crucial_not_fragmented {w : Op (Fin d) m} {D : State n d}
    (P : Parameters w D) (qs : Input n d) (t) (absent : ¬ P.Lifts qs t)
    (individual : ∀ r, P.Lifts (single w D qs r) t) : ¬ Fragmented (listNetwork qs) := by
  classical
  rintro ⟨U,⟨_,hx,r,i,rfl⟩,⟨_,hy,s,j,rfl⟩,sep⟩
  obtain ⟨a,sa,la⟩ := individual r
  obtain ⟨b,sb,lb⟩ := individual s
  let y : DomainAssignment D := fun v => if v ∈ U then b v else a v
  apply absent; refine ⟨y,fun k => ?_,fun v => ?_⟩
  · rcases sep k with inside | outside
    · have ne : k ≠ s := by rintro rfl; exact hy (inside j)
      obtain ⟨l,eqn⟩ := List.mem_iff_get.mp (single_keeps_other (w := w) (D := D) qs s k ne)
      have sat := sb l
      change ((single w D qs s).get l).Satisfied _ at sat
      rw [eqn] at sat
      have same : y.values ∘ (qs.get k).scope = b.values ∘ (qs.get k).scope :=
        funext fun i => congrArg Subtype.val (ite_eq_left (inside i))
      exact (congrArg (fun t => t ∈ (qs.get k).rows) same).mpr sat
    · have ne : k ≠ r := by rintro rfl; exact outside i hx
      obtain ⟨l,eqn⟩ := List.mem_iff_get.mp (single_keeps_other (w := w) (D := D) qs r k ne)
      have sat := sa l
      change ((single w D qs r).get l).Satisfied _ at sat
      rw [eqn] at sat
      have same : y.values ∘ (qs.get k).scope = a.values ∘ (qs.get k).scope :=
        funext fun i => congrArg Subtype.val (ite_eq_right (outside i))
      exact (congrArg (fun t => t ∈ (qs.get k).rows) same).mpr sat
  · by_cases side : v ∈ U <;> simp [y,side,la,lb]

theorem split_or_linked (W : Input n d) (D : State n d)
    (nf : ¬ Fragmented (listNetwork W)) (one : OneConsistent (listNetwork W) D)
    (noneFound : (List.finRange n).find? (PolyNonlinked.canSplit W D) = none) :
    InstanceLinked (listNetwork W) D := by
  intro u ou a b ha hb
  by_contra missing
  apply List.find?_eq_none.mp noneFound u (List.mem_finRange _)
  apply Bool.and_eq_true_iff.mpr; refine ⟨(active_iff ..).mpr ou,decide_eq_true ⟨a,ha,⟨b,hb,?_⟩,?_⟩⟩
  · exact Classical.not_not.mp (fun h => missing ((outside_spec ha hb).mp h))
  · intro v av
    let path := (walk_of_not_fragmented nf ou ((active_iff ..).mp av)).some
    obtain ⟨c,h⟩ := path.supports_forward one ha
    exact ⟨c,Walk.end_mem h,(outside_spec ha (Walk.end_mem h)).mpr ⟨path,h⟩⟩

end ZhukCSP.PolyWeakening
