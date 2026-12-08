import ZhukCSP.PolyCoordinateProbe

namespace ZhukCSP.PolyCoordinate

open Gaussian

structure Sweep (p n : Nat) where
  free : Finset (Fin n)
  rows : List (Row (ZMod p) n)

variable {p n : Nat} [Fact p.Prime]

def advance (query : Oracle p n) (s : Sweep p n) (j : Fin n) : Sweep p n :=
  let test := query (insert j s.free)
  match missAt test with
  | none => ⟨insert j s.free,s.rows⟩
  | some t => ⟨s.free,recoverEquation p test t :: s.rows⟩

structure Describes (U : Set (Points p n)) (seen : Finset (Fin n)) (s : Sweep p n) : Prop where
  included : s.free ⊆ seen
  independent : ∀ x, Projects U s.free x
  determines : ∀ x ∈ U, ∀ y ∈ U, Agree s.free x y → Agree seen x y
  equations : ∀ y, Satisfies s.rows y ↔ Projects U seen y

theorem advance_spec (U : Set (Points p n)) (heap : HeapClosed U) (query : Oracle p n)
    (correct : ∀ mask y, query mask y = true ↔ Projects U mask y)
    {seen s} (h : Describes U seen s) (j : Fin n) : Describes U (insert j seen) (advance query s j) := by
  let S := s.free
  let I := insert j S
  let test := query I
  have shape := projection_shape U heap S h.independent j
  have join (y) : Projects U (insert j seen) y ↔ Projects U seen y ∧ Projects U I y := by
    constructor
    · rintro ⟨x,hx,a⟩; refine ⟨⟨x,hx,fun i hi => a i (Finset.mem_insert_of_mem hi)⟩,x,hx,?_⟩
      exact fun i hi => a i (Finset.insert_subset_insert _ h.included hi)
    · rintro ⟨⟨x,hx,old⟩,z,hz,both⟩
      have agrees := h.determines z hz x hx (fun i hi => (both i (Finset.mem_insert_of_mem hi)).trans (old i (h.included hi)).symm)
      refine ⟨z,hz,fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact both _ (Finset.mem_insert_self ..)
      · exact (agrees _ hi).trans (old _ hi)
  cases outcome : missAt test with
  | none =>
    have full := full_of_no_miss test outcome (by
      rcases shape with all | ⟨f,c,spec,_⟩
      · exact Or.inl (fun y => (correct I y).mpr (all y))
      · exact Or.inr ⟨f,c,fun y => (correct I y).trans (spec y)⟩)
    have covers y := (correct I y).mp (full y)
    rw [advance,show missAt (query (insert j s.free)) = none from outcome]
    refine ⟨Finset.insert_subset_insert _ h.included,covers,?_,fun y => ?_⟩
    · intro x hx y hy a i hi
      rcases Finset.mem_insert.mp hi with rfl | mem
      · exact a _ (Finset.mem_insert_self ..)
      · exact h.determines x hx y hy (fun i hi => a i (Finset.mem_insert_of_mem hi)) i mem
    · exact (h.equations y).trans (((and_iff_left (covers y)).symm).trans (join y).symm)
  | some t =>
    have reject : test t = false := by
      simpa using List.find?_some (p := fun y => !test y) outcome
    rcases shape with full | ⟨f,c,spec,fd⟩
    · exact Bool.noConfusion (reject.symm.trans ((correct I t).mpr (full t)))
    have equation y : test y = true ↔ f y = c := (correct I y).trans (spec y)
    have miss : f t ≠ c := fun e => Bool.noConfusion (reject.symm.trans ((equation t).mpr e))
    rw [advance,show missAt (query (insert j s.free)) = some t from outcome]
    refine ⟨h.included.trans (Finset.subset_insert ..),h.independent,?_,fun y => ?_⟩
    · intro x hx y hy a i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact fd x hx y hy a
      · exact h.determines x hx y hy a i hi
    · change Satisfies (recoverEquation p test t :: s.rows) y ↔ _
      rw [join,← h.equations,← correct I y,← recoverEquation_correct p test f c equation t miss]
      simp [Satisfies,and_comm]

def learnAll (query : Oracle p n) : Option (List (Row (ZMod p) n)) :=
  if query ∅ 0 then some (((List.finRange n).foldl (advance query) ⟨∅,[]⟩).rows) else none

theorem learnAll_spec (U : Set (Points p n)) (heap : HeapClosed U) (query : Oracle p n)
    (correct : ∀ mask y, query mask y = true ↔ Projects U mask y) (x : Points p n) :
    (∃ rows ∈ learnAll query, Satisfies rows x) ↔ x ∈ U := by
  by_cases live : query ∅ 0 = true
  · obtain ⟨a,ha,_⟩ := (correct _ _).mp live
    have init : Describes U ∅ (⟨∅,[]⟩ : Sweep p n) := by
      refine ⟨Finset.Subset.refl _,fun _ => ⟨a,ha,by simp [Agree]⟩,fun _ _ _ _ h => h,fun _ => ?_⟩
      simp [Satisfies,Projects,Agree]; exact ⟨a,ha⟩
    have fold (xs : List (Fin n)) (seen) (s : Sweep p n) (base : Describes U seen s) :
        Describes U (xs.toFinset ∪ seen) (xs.foldl (advance query) s) := by
      induction xs generalizing seen s with
      | nil => simpa using base
      | cons j xs ih =>
        have next := ih _ _ (advance_spec U heap query correct base j)
        simpa [Finset.union_insert,Finset.insert_union] using next
    have all := fold (List.finRange n) _ _ init
    have univ : (List.finRange n).toFinset ∪ ∅ = Finset.univ := by ext i; simp
    rw [univ] at all
    simp only [learnAll,live,ite_true,Option.mem_some_iff,exists_eq_left']
    apply (all.equations x).trans; constructor
    · rintro ⟨y,hy,same⟩; exact (funext (fun i => same i (Finset.mem_univ i))) ▸ hy
    · intro h; exact ⟨x,h,fun _ _ => rfl⟩
  · simp [learnAll,live]; intro hx; exact live ((correct _ _).mpr ⟨x,hx,by simp [Agree]⟩)

end ZhukCSP.PolyCoordinate
