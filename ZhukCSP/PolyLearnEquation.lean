import ZhukCSP.PolyRestrictionLaws

namespace ZhukCSP.PolyMixed

open Gaussian

variable {k : Nat} {p dim : Fin k → Nat} [hp : ∀ i, Fact (p i).Prime]

abbrev Learned (p dim : Fin k → Nat) := (i : Fin k) × Row (ZMod (p i)) (dim i)

/-- Recover in each characteristic and keep the first nonzero coefficient
vector. Every probe changes only one coordinate of the excluded tuple. -/
def discover (test : Space p dim → Bool) (t : Space p dim) : Option (Learned p dim) :=
  (List.finRange k).findSome? fun i =>
    let row := learn i test t
    if ∃ j, row.coeff.get j ≠ 0 then some ⟨i,row⟩ else none

def Accepts (row : Learned p dim) (x : Space p dim) : Prop :=
  let i := row.1
  row.2.dot (x i) = row.2.rhs

theorem flat_probe {test : Space p dim → Bool} {t : Space p dim} {i}
    (miss : ∀ z, test (Function.update t i z) = false) (j) :
    (learn i test t).coeff.get j = 0 := by
  change (Vector.ofFn _)[j.val] = 0
  simp [axisCoefficient,miss]

theorem nonzero_at_hit {test : Space p dim → Bool} {t x : Space p dim} {i}
    (hit : (learn i test t).dot (x i) = (learn i test t).rhs) :
    ∃ j, (learn i test t).coeff.get j ≠ 0 := by
  by_contra! h
  let r := learn i test t
  have zero (u : Tuple (ZMod (p i)) (dim i)) : r.dot u = 0 := by simp [Row.dot,r,h]
  have e : (0 : ZMod (p i)) = 1 + 0 := (zero _).symm.trans (hit.trans (congrArg (1 + ·) (zero _)))
  simp at e

theorem discover_hyperplane (distinct : Function.Injective p)
    (test : Space p dim → Bool) (t : Space p dim) (miss : test t = false)
    (i : Fin k) (f : Space p dim →+ ZMod (p i)) (c : ZMod (p i))
    (onto : Function.Surjective f) (spec : ∀ x, test x = true ↔ f x = c) :
    discover test t = some ⟨i,learn i test t⟩ := by
  have prime j := (hp j).out
  obtain ⟨x,hx⟩ := onto c
  have live := nonzero_at_hit ((learn_correct prime distinct i test t f c spec miss x).mpr ((spec x).mpr hx))
  have dark j (ne : j ≠ i) : ¬ ∃ z, (learn j test t).coeff.get z ≠ 0 := by
    rintro ⟨z,hz⟩
    apply hz; apply flat_probe
    intro y; apply Bool.eq_false_iff.mpr; intro yes
    have eqn := (spec _).mp yes
    rw [factors prime distinct i,Function.update_of_ne ne.symm] at eqn
    have bad := (spec t).mpr ((factors prime distinct i f t).trans eqn)
    simp [miss] at bad
  let testRow (j : Fin k) : Option (Learned p dim) :=
    if ∃ z, (learn j test t).coeff.get z ≠ 0 then some ⟨j,learn j test t⟩ else none
  have scan (xs : List (Fin k)) (mem : i ∈ xs) :
      xs.findSome? testRow = some ⟨i,learn i test t⟩ := by
    induction xs with
    | nil => contradiction
    | cons a xs ih =>
      by_cases eqn : a = i
      · subst a; simp [List.findSome?,testRow,live]
      · simpa [List.findSome?,testRow,dark _ eqn] using ih (List.mem_cons.mp mem |>.resolve_left (Ne.symm eqn))
  exact scan _ (List.mem_finRange i)

theorem discover_empty {test : Space p dim → Bool} (empty : ∀ x, test x = false) (t) :
    discover test t = none := by
  have zero i j := flat_probe (t := t) (i := i) (fun z => empty (Function.update t i z)) j
  simp [discover,zero]

/-- Classification plus one failed full-tuple query makes the entire learning
decision executable, including the empty case and selection of the prime. -/
theorem discover_spec (distinct : Function.Injective p) (test : Space p dim → Bool) (t : Space p dim)
    (miss : test t = false) (shape : (∀ x, test x = false) ∨
      ∃ (q : Nat) (_ : q.Prime) (f : Space p dim →+ ZMod q) (c : ZMod q),
        Function.Surjective f ∧ ∀ x, test x = true ↔ f x = c) :
    match discover test t with
    | none => ∀ x, test x = false
    | some row => ∀ x, Accepts row x ↔ test x = true := by
  rcases shape with empty | ⟨q,prime,f,c,onto,spec⟩
  · rw [discover_empty empty]; exact empty
  · let _ : Fact q.Prime := ⟨prime⟩
    obtain ⟨i,rfl⟩ := characteristic_occurs (fun i => (hp i).out) f onto
    rw [discover_hyperplane distinct test t miss i f c onto spec]
    exact learn_correct (fun i => (hp i).out) distinct i test t f c spec miss

end ZhukCSP.PolyMixed
