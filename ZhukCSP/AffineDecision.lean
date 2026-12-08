import ZhukCSP.AffineCSP

namespace ZhukCSP

abbrev listNetwork (qs : List (Table V A)) : Fin qs.length → Table V A := qs.get

/-- Fixed-template labels for all variables in one prime field. -/
structure FieldChart (V A : Type) where
  p : Nat
  prime : Fact p.Prime
  code : V → A → ZMod p

namespace FieldChart

variable [Fintype A] [DecidableEq A] (F : FieldChart (Fin n) A)

def imageTable (D : Domains (Fin n) A) (q : Table (Fin n) A) : Table (Fin n) (ZMod F.p) :=
  ⟨q.arity,q.scope,(q.rows.filter (q.Valid D)).image (fun t i => F.code (q.scope i) (t i))⟩

def unary (D : Domains (Fin n) A) (v : Fin n) : Table (Fin n) (ZMod F.p) := by
  let _ := F.prime
  exact ⟨1,fun _ => v,Finset.univ.filter (fun t => ∃ a, (v,a) ∈ D ∧ F.code v a = t 0)⟩

def tables (qs : List (Table (Fin n) A)) (D : Domains (Fin n) A) :=
  qs.map (F.imageTable D) ++ (List.finRange n).map (F.unary D)

def Saturated (D : Domains (Fin n) A) (q : Table (Fin n) A) :=
  ∀ t : Tuple A q.arity, (∀ i, (q.scope i,t i) ∈ D) →
    (∀ i j, q.scope i = q.scope j → t i = t j) →
    (fun i => F.code (q.scope i) (t i)) ∈ (F.imageTable D q).rows → t ∈ q.rows

instance (D : Domains (Fin n) A) (q : Table (Fin n) A) : Decidable (F.Saturated D q) := by
  let _ := F.prime
  unfold Saturated imageTable; dsimp only; infer_instance

def affineTest (q : Table (Fin n) (ZMod F.p)) : Bool := by
  let _ := F.prime
  exact decide (∀ x ∈ q.rows, ∀ y ∈ q.rows, ∀ z ∈ q.rows, x-y+z ∈ q.rows)

omit [Fintype A] [DecidableEq A] in
theorem affineTest_iff (q : Table (Fin n) (ZMod F.p)) :
    F.affineTest q = true ↔ HeapClosed (↑q.rows : Set (Tuple (ZMod F.p) q.arity)) := by
  let _ := F.prime
  exact decide_eq_true_iff

/-- A successful field test runs the existing Gaussian solver. Failure of
a saturation or affine-closure check asks the caller to continue searching. -/
def attempt (qs : List (Table (Fin n) A)) (D : Domains (Fin n) A) : Option Bool := by
  let _ := F.prime
  exact if qs.all (fun q => decide (F.Saturated D q)) && (F.tables qs D).all F.affineTest then
    some (Gaussian.solve n (Gaussian.compileTables F.p (F.tables qs D))).isSome else none

omit [Fintype A] in
theorem imageTable_solution {q : Table (Fin n) A} {D : Domains (Fin n) A} {s : Fin n → A}
    (hd : InDomain s D) (h : q.Satisfied s) : (F.imageTable D q).Satisfied (fun v => F.code v (s v)) := by
  apply Finset.mem_image.mpr
  exact ⟨s ∘ q.scope,Finset.mem_filter.mpr ⟨h,h,fun _ => hd _,fun _ _ e => congrArg s e⟩,rfl⟩

theorem unary_iff (D : Domains (Fin n) A) (v : Fin n) (s : Fin n → ZMod F.p) :
    (F.unary D v).Satisfied s ↔ ∃ a, (v,a) ∈ D ∧ F.code v a = s v := by
  unfold unary Table.Satisfied; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]

theorem quotient_solvable_iff (qs : List (Table (Fin n) A)) (D : Domains (Fin n) A)
    (sat : ∀ q ∈ qs, F.Saturated D q) :
    (∃ z, ∀ q ∈ F.tables qs D, q.Satisfied z) ↔ ∃ s, NetworkSolution (listNetwork qs) D s := by
  constructor
  · rintro ⟨z,hz⟩
    have unarySol v := (F.unary_iff D v z).mp (hz _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨v,List.mem_finRange v,rfl⟩)))
    choose s hd hs using unarySol
    refine ⟨s,hd,fun r => ?_⟩
    let q := qs.get r
    have hq := hz (F.imageTable D q) (List.mem_append_left _ (List.mem_map.mpr ⟨q,List.get_mem ..,rfl⟩))
    apply sat q (List.get_mem ..) (s ∘ q.scope) (fun i => hd _) (fun _ _ e => congrArg s e)
    have e : (fun i => F.code (q.scope i) ((s ∘ q.scope) i)) = z ∘ q.scope := funext (fun i => hs _)
    rw [e]; exact hq
  · rintro ⟨s,hd,hs⟩
    refine ⟨fun v => F.code v (s v),fun q hq => ?_⟩
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
      exact F.imageTable_solution hd (hs i)
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      exact (F.unary_iff ..).mpr ⟨_,hd v,rfl⟩

theorem attempt_correct (qs : List (Table (Fin n) A)) (D : Domains (Fin n) A) {b}
    (h : F.attempt qs D = some b) : b = true ↔ ∃ s, NetworkSolution (listNetwork qs) D s := by
  let _ := F.prime
  unfold attempt at h
  split at h
  next test =>
    obtain ⟨sat,aff⟩ := Bool.and_eq_true_iff.mp test
    have eqn := Option.some.inj h
    rw [← eqn,Gaussian.affineCSP_decision F.p _ (fun q hq => (F.affineTest_iff q).mp (List.all_eq_true.mp aff q hq))]
    exact F.quotient_solvable_iff qs D (fun q hq => of_decide_eq_true (List.all_eq_true.mp sat q hq))
  next => contradiction

end FieldChart
end ZhukCSP
