import ZhukCSP.PolyOracleProgram

namespace ZhukCSP.PolyMeter.Program

def visit (f : A → Program Q B) : List A → Program Q (List B)
  | [] => pure []
  | x :: xs => do
      let b ← f x
      let bs ← visit f xs
      return b :: bs

@[simp] theorem value_visit (o : Q → Bool) (f : A → Program Q B) (xs) :
    value o (visit f xs) = xs.map (fun x => value o (f x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [visit,ih]

theorem fits_visit {ok : Q → Prop} (f : A → Program Q B) (xs : List A)
    (h : ∀ a ∈ xs, Fits ok b c (f a)) : Fits ok (xs.length*b) (xs.length*c) (visit f xs) := by
  induction xs with
  | nil => constructor
  | cons a xs ih =>
    simp only [visit,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*b) b,Nat.add_comm (xs.length*c) c]
    apply (h a (by simp)).bind; intro y
    simpa using (ih (fun z hz => h z (List.mem_cons_of_mem _ hz))).bind
      (b' := 0) (q' := 0) (f := fun ys => pure (y::ys)) (fun _ => Fits.result _)

def scan (f : A → Program Q (Option B)) : List A → Program Q (Option B)
  | [] => pure none
  | x :: xs => do
      match ← f x with
      | some b => return some b
      | none => scan f xs

@[simp] theorem value_scan (o : Q → Bool) (f : A → Program Q (Option B)) (xs : List A) :
    value o (scan f xs) = xs.findSome? (fun x => value o (f x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [scan,value_bind,List.findSome?_cons]
    cases value o (f a) <;> first | exact ih | rfl

theorem fits_scan {ok : Q → Prop} (f : A → Program Q (Option B)) (xs : List A)
    (h : ∀ a ∈ xs, Fits ok b c (f a)) : Fits ok (xs.length*b) (xs.length*c) (scan f xs) := by
  induction xs with
  | nil => constructor
  | cons a xs ih =>
    simp only [scan,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*b) b,Nat.add_comm (xs.length*c) c]
    apply (h a (by simp)).bind
    intro res; cases res with
    | none => exact ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    | some y => constructor

def fold (f : A → B → Program Q A) : List B → A → Program Q A
  | [], a => pure a
  | x::xs, a => do fold f xs (← f a x)

@[simp] theorem value_fold (o : Q → Bool) (f : A → B → Program Q A) (xs : List B) (a) :
    value o (fold f xs a) = xs.foldl (fun z x => value o (f z x)) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [fold,ih]

theorem fits_fold {ok : Q → Prop} (f : A → B → Program Q A) (xs : List B) (a)
    (h : ∀ a x, x ∈ xs → Fits ok b c (f a x)) :
    Fits ok (xs.length*b) (xs.length*c) (fold f xs a) := by
  induction xs generalizing a with
  | nil => constructor
  | cons x xs ih =>
    simp only [fold,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*b) b,Nat.add_comm (xs.length*c) c]
    exact (h a x (by simp)).bind (fun z => ih z (fun v j hj => h v j (List.mem_cons_of_mem _ hj)))

/-- Reserve the bit work of one local instruction block before continuing. -/
def charge (b : Nat) (f : Unit → Program Q A) : Program Q A := .spend b f

@[simp] theorem value_charge (o : Q → Bool) (b) (f : Unit → Program Q A) :
    value o (charge b f) = value o (f ()) := rfl

end ZhukCSP.PolyMeter.Program
