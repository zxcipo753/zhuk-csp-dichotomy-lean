import ZhukCSP.PolyGaussianParameters

namespace ZhukCSP.PolyFieldTape

/-- Bounded field digits on a tape: one mark per successor and a terminal
zero. The width is bounded by the size of the fixed template. -/
abbrev Digit (p : Nat) := {bs : List Unit // bs.length < p}

def encode [NeZero p] (z : ZMod p) : Digit p :=
  ⟨List.replicate z.val (), by simpa using z.val_lt⟩

def value (x : Digit p) : ZMod p := x.val.length

theorem value_encode [NeZero p] (z : ZMod p) : value (encode z) = z := by simp [value,encode]

/-- Move two sequential tape heads. Each frame tests the table tag and,
when a cell exists, the next selector bit. -/
def fetch (fallback : A) : List Unit → List A → A × Nat
  | _,[] => (fallback,1)
  | [],x::_ => (x,2)
  | _::bs,_::xs =>
    let v := fetch fallback bs xs
    (v.1,v.2+2)

theorem fetch_get (fallback : A) (bs : List Unit) (xs : List A) (inRange : bs.length < xs.length) :
    fetch fallback bs xs = (xs[bs.length],2*(bs.length+1)) := by
  induction bs generalizing xs with
  | nil => cases xs with
    | nil => exact (Nat.lt_irrefl 0 inRange).elim
    | cons x xs => rfl
  | cons a bs ih =>
    cases xs with
    | nil => simp at inRange
    | cons z zs =>
      have h : bs.length < zs.length := by simpa using inRange
      simp [fetch,ih zs h,Nat.mul_add]

/-- Copy the accessed field onto the result tape. A tag is read and
written for each mark, including the terminal zero. -/
def copy : List Unit → List Unit × Nat
  | [] => ([],2)
  | _::xs => let r := copy xs; (()::r.1,r.2+2)

theorem copy_spec (xs : List Unit) : copy xs = (xs,2*(xs.length+1)) := by
  induction xs with
  | nil => rfl
  | cons z zs ih => simp [copy,ih,Nat.mul_add]

structure ROM (p : Nat) where
  cells : List (List (Digit p))
  rows : cells.length = p
  cols : ∀ row ∈ cells, row.length = p

/-- Table synthesis runs once for a fixed field, outside instance solving. -/
def build [NeZero p] (op : ZMod p → ZMod p → ZMod p) : ROM p where
  cells := List.ofFn fun a : Fin p => List.ofFn fun b : Fin p => encode (op a.val b.val)
  rows := by simp
  cols row h := by obtain ⟨a,rfl⟩ := List.mem_ofFn.mp h; simp

def applyROM [NeZero p] (r : ROM p) (x y : Digit p) : Digit p × Nat :=
  let row := fetch [] x.val r.cells
  let entry := fetch (encode 0) y.val row.1
  let out := copy entry.1.val
  (⟨out.1,by dsimp only [out]; rw [copy_spec]; exact entry.1.property⟩,row.2+entry.2+out.2)

theorem applyROM_spec [NeZero p] (op : ZMod p → ZMod p → ZMod p) (x y : Digit p) :
    let z := applyROM (build op) x y
    value z.1 = op (value x) (value y) ∧
    z.2 = 2*(x.val.length+1)+2*(y.val.length+1)+2*(z.1.val.length+1) := by
  let r := build op
  have hx : x.val.length < r.cells.length := r.rows.symm ▸ x.property
  have hy : y.val.length < r.cells[x.val.length].length := by rw [r.cols _ (List.getElem_mem _)]; exact y.property
  dsimp only [applyROM,value]
  rw [fetch_get [] _ _ hx,fetch_get (encode 0) _ _ hy,copy_spec]
  simp [r,build,encode]

theorem applyROM_bound [NeZero p] (op : ZMod p → ZMod p → ZMod p) (x y : Digit p) :
    (applyROM (build op) x y).2 ≤ 6*p := by
  have z := (applyROM_spec op x y).2
  have ha := x.property
  have hb := y.property
  have hc := (applyROM (build op) x y).1.property
  omega

end ZhukCSP.PolyFieldTape
