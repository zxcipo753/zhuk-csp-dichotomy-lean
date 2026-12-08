import ZhukCSP.CycleAlgebra
import ZhukCSP.SearchCuts
import Mathlib.Logic.Encodable.Pi

namespace ZhukCSP.PolyWeakening

open Search

/-- A relation on the old scope evaluated on assignments in the current
domains. Repeated occurrences must have equal values. -/
def Coherent (q : Table (Fin n) (Fin d)) (D : State n d) (t : Tuple (Fin d) q.arity) :=
  (∀ i, (q.scope i,t i) ∈ D) ∧ ∀ i j, q.scope i = q.scope j → t i = t j

instance (q : Table (Fin n) (Fin d)) (D : State n d) (t : Tuple (Fin d) q.arity) :
    Decidable (Coherent q D t) := by unfold Coherent; infer_instance

def withRows (q : Table (Fin n) (Fin d)) (U : Finset (Tuple (Fin d) q.arity)) :
    Table (Fin n) (Fin d) := ⟨q.arity,q.scope,U⟩

/-- Padding a relation on a smaller scope with dummy columns realizes it as
a relation on this scope. Strictness is tested on coherent, in-domain rows. -/
def Strict (w : Op (Fin d) m) (D : State n d) (q : Table (Fin n) (Fin d))
    (U : Finset (Tuple (Fin d) q.arity)) :=
  (∀ t ∈ U, Coherent q D t) ∧ (∀ t, q.Valid D t → t ∈ U) ∧
  (∃ t ∈ U, t ∉ q.rows) ∧ (withRows q U).ClosedRows (fun _ => w)

instance (w : Op (Fin d) m) (D : State n d) (q : Table (Fin n) (Fin d)) (U) :
    Decidable (Strict w D q U) := by unfold Strict Table.ClosedRows; infer_instance

def supersets (w : Op (Fin d) m) (D : State n d) (q : Table (Fin n) (Fin d)) :=
  ((Finset.univ : Finset (Tuple (Fin d) q.arity)).powerset).filter (Strict w D q)

def ordered [Encodable α] (s : Finset α) :=
  letI : LinearOrder α := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  s.sort (· ≤ ·)

def alternatives (w : Op (Fin d) m) (D : State n d) (q : Table (Fin n) (Fin d)) :=
  (ordered (supersets w D q)).map (withRows q)

theorem all_supersets (w : Op (Fin d) m) (D : State n d) (q : Table (Fin n) (Fin d)) (U) :
    U ∈ supersets w D q ↔ Strict w D q U := by simp [supersets]

theorem alternatives_bound (w : Op (Fin d) m) (D : State n d) (q : Table (Fin n) (Fin d)) :
    (supersets w D q).card ≤ 2 ^ (d ^ q.arity) := by
  simpa [supersets] using Finset.card_le_card (Finset.filter_subset (Strict w D q)
    (Finset.univ : Finset (Tuple (Fin d) q.arity)).powerset)

def every (w : Op (Fin d) m) (D : State n d) (qs : Input n d) :=
  qs.flatMap (alternatives w D)

def single (w : Op (Fin d) m) (D : State n d) (qs : Input n d) (j : Fin qs.length) :=
  qs.take j.val ++ alternatives w D (qs.get j) ++ qs.drop (j.val+1)

theorem weaker_row {w : Op (Fin d) m} {D : State n d} {q : Table (Fin n) (Fin d)} {s}
    (dom : InDomain s D) (sat : q.Satisfied s) {b} (mem : b ∈ alternatives w D q) : b.Satisfied s := by
  obtain ⟨U,hU,rfl⟩ := List.mem_map.mp mem
  have h : Strict w D q U := (all_supersets ..).mp (by simpa [ordered] using hU)
  exact h.2.1 _ ⟨sat,fun _ => dom _,fun _ _ e => congrArg s e⟩

theorem every_solution {w : Op (Fin d) m} {qs : Input n d} {D : State n d} {s}
    (sol : NetworkSolution (listNetwork qs) D s) :
    NetworkSolution (listNetwork (every w D qs)) D s := by
  refine ⟨sol.1,fun j => ?_⟩
  obtain ⟨q,mem,h⟩ := List.mem_flatMap.mp ((every w D qs).get_mem j)
  obtain ⟨r,rfl⟩ := List.mem_iff_get.mp mem
  exact weaker_row sol.1 (sol.2 r) h

theorem single_solution {w : Op (Fin d) m} {qs : Input n d} {D : State n d} {s}
    (sol : NetworkSolution (listNetwork qs) D s) (j : Fin qs.length) :
    NetworkSolution (listNetwork (single w D qs j)) D s := by
  have old {q} (mem : q ∈ qs) : q.Satisfied s := by
    obtain ⟨r,rfl⟩ := List.mem_iff_get.mp mem; exact sol.2 r
  refine ⟨sol.1,fun i => ?_⟩
  rcases List.mem_append.mp ((single w D qs j).get_mem i) with h | h
  · rcases List.mem_append.mp h with ht | hw
    · exact old (List.mem_of_mem_take ht)
    · exact weaker_row sol.1 (sol.2 j) hw
  · exact old (List.mem_of_mem_drop h)

end ZhukCSP.PolyWeakening
