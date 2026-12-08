import ZhukCSP.PolyHyperplane

namespace ZhukCSP.PolyGaussian

open Gaussian

structure Family (K : Type) (n : Nat) where
  dim : Nat
  eval : Tuple K dim → Tuple K n

def freeHead (F : Family K n) : Family K (n+1) :=
  ⟨F.dim+1,fun x => Fin.cons (x 0) (F.eval (Fin.tail x))⟩

def forcedHead [Field K] (p : Row K (n+1)) (F : Family K n) : Family K (n+1) :=
  ⟨F.dim,fun x => extend (some p) (F.eval x)⟩

/-- Retain each free variable, and back-substitute every pivot variable. -/
def parametrize [Field K] [DecidableEq K] : (n : Nat) → List (Row K n) → Option (Family K n)
  | 0, rs => if rs.all (fun r => decide (r.rhs = 0)) then some ⟨0,id⟩ else none
  | n+1, rs =>
    let pivotRow := pivot rs
    let rest := parametrize n (descend pivotRow rs)
    match pivotRow with
    | none => rest.map freeHead
    | some p => rest.map (forcedHead p)

theorem descend_of_solution [Field K] [DecidableEq K] (rs : List (Row K (n+1))) {x}
    (sat : Satisfies rs x) : Satisfies (descend (pivot rs) rs) (Fin.tail x) := by
  have full (r) (hr : r ∈ rs) : r.head*x 0 + r.tail.dot (Fin.tail x) = r.rhs := by
    simpa only [← dot_cons,Fin.cons_self_tail] using sat r hr
  cases eqn : pivot rs with
  | none =>
    intro r hr; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    have zero : a.head = 0 := by simpa using List.find?_eq_none.mp eqn a ha
    simpa only [Row.tail,zero,zero_mul,zero_add] using full a ha
  | some p =>
    intro r hr; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    rw [eliminate_dot]; change _ = p.head*a.rhs - a.head*p.rhs
    linear_combination p.head*(full a ha) - a.head*(full p (List.mem_of_find?_eq_some eqn))

theorem map_mem {o : Option α} {f : α → β} {y : β} :
    y ∈ o.map f ↔ ∃ x ∈ o, f x = y := Option.map_eq_some_iff

theorem range_spec [Field K] [DecidableEq K] (n : Nat) (rs : List (Row K n)) (x : Tuple K n) :
    (∃ F ∈ parametrize n rs, ∃ u, F.eval u = x) ↔ Satisfies rs x := by
  induction n with
  | zero =>
    by_cases h : rs.all (fun r => decide (r.rhs = 0)) = true
    · simp only [parametrize,h,ite_true,Option.mem_some_iff,exists_eq_left']
      exact ⟨fun _ r hr => by simpa [Row.dot] using (of_decide_eq_true (List.all_eq_true.mp h r hr)).symm,
        fun _ => ⟨x,rfl⟩⟩
    · simp [parametrize,h]
      intro sat; apply h; apply List.all_eq_true.mpr
      intro r hr; simpa [Row.dot,eq_comm] using sat r hr
  | succ n ih =>
    cases e : pivot rs with
    | none =>
      have zero (r) (hr : r ∈ rs) : r.head = 0 := by simpa using List.find?_eq_none.mp e r hr
      simp only [parametrize,e,map_mem]
      constructor
      · rintro ⟨_,⟨F,mem,rfl⟩,u,rfl⟩
        have sat := (ih _ _).mp ⟨F,mem,Fin.tail u,rfl⟩
        intro r hr; rw [show (freeHead F).eval u = Fin.cons _ _ from rfl,dot_cons,zero r hr,zero_mul,zero_add]
        exact sat _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
      · intro sat
        have child := descend_of_solution rs sat; rw [e] at child
        obtain ⟨F,mem,u,hu⟩ := (ih _ _).mpr child
        refine ⟨freeHead F,⟨F,mem,rfl⟩,Fin.cons (x 0) u,?_⟩
        simp [freeHead,hu,Fin.tail_cons]
    | some p =>
      have nz : p.head ≠ 0 := of_decide_eq_true
        (List.find?_some (p := fun r : Row K (n+1) => decide (r.head ≠ 0)) e)
      simp only [parametrize,e,map_mem]
      constructor
      · rintro ⟨_,⟨F,mem,rfl⟩,u,rfl⟩
        have sat := (ih _ _).mp ⟨F,mem,u,rfl⟩
        have h : Satisfies (descend (pivot rs) rs) (F.eval u) := by rwa [e]
        simpa only [forcedHead,e] using extend_solution rs h
      · intro sat
        have child := descend_of_solution rs sat; rw [e] at child
        obtain ⟨F,mem,u,hu⟩ := (ih _ _).mpr child
        have pivotEq := sat p (List.mem_of_find?_eq_some e)
        rw [← Fin.cons_self_tail x,dot_cons] at pivotEq
        refine ⟨forcedHead p F,⟨F,mem,rfl⟩,u,?_⟩
        simp only [forcedHead,hu,extend]
        have eqn : (p.rhs-p.tail.dot (Fin.tail x))/p.head = x 0 :=
          (div_eq_iff nz).mpr (by linear_combination -pivotEq)
        rw [eqn,Fin.cons_self_tail]

theorem dim_le [Field K] [DecidableEq K] {rs : List (Row K n)} {F} (mem : F ∈ parametrize n rs) : F.dim ≤ n := by
  induction n with
  | zero =>
    unfold parametrize at mem; split at mem
    next => cases mem; rfl
    next => contradiction
  | succ n ih =>
    cases e : pivot rs with
    | none =>
      obtain ⟨G,h,rfl⟩ := map_mem.mp (by simpa only [parametrize,e] using mem)
      exact Nat.succ_le_succ (ih h)
    | some p =>
      obtain ⟨G,h,rfl⟩ := map_mem.mp (by simpa only [parametrize,e] using mem)
      exact (ih h).trans (Nat.le_succ _)

end ZhukCSP.PolyGaussian
