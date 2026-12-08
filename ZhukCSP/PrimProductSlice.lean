import ZhukCSP.PrimGaussianFamily
import ZhukCSP.PrimCoordinateSweep
import ZhukCSP.PrimLinearRegular

namespace ZhukCSP.StoredGaussian

open Gaussian PolyMixed

variable {k : Nat} {q dim : Fin k → Nat}

/-- Assemble dependent blocks in address order. Each block value is computed once. -/
def ProductPoint.generate (f : ∀ i, Prim (Block q dim i)) : Prim (ProductPoint q dim) :=
  let cell i := Prim.seq (f i) fun a => Prim.ret (Sigma.mk i a)
  Prim.seqEq (Prim.tabulate k cell) fun data eqn =>
    Prim.ret ⟨data,fun i => by rw [eqn,Prim.tabulate_get]; rfl⟩

theorem ProductPoint.generate_block (f : ∀ i, Prim (Block q dim i)) (i : Fin k) :
    (((ProductPoint.generate f).1).block i).1 = (f i).1 := by
  let z := (ProductPoint.generate f).1
  have hit : z.blocks.get i = ⟨i,(f i).1⟩ := Prim.tabulate_get .. 
  have unpack (e : Sigma (Block q dim)) (he : e = Sigma.mk i (f i).1) :
      cast (congrArg (Block q dim) (congrArg Sigma.fst he)) e.2 = (f i).1 := by subst e; rfl
  exact unpack _ hit

theorem ProductPoint.generate_cost (f : ∀ i, Prim (Block q dim i)) (b : Nat) (hb : ∀ i, (f i).2 ≤ b) :
    (ProductPoint.generate f).2 ≤ 2+k*(b+5) := by
  change (Prim.tabulate k _).steps+0 ≤ _
  rw [Nat.add_zero]
  exact Prim.tabulate_cost _ b (fun i => hb i)

variable {width : Vector Nat k}

/-- One elimination affects exactly one prime. The widths of the other
blocks are copied, and their parameter vectors are shared. -/
structure BlockCut (q : Fin k → Nat) (width : Vector Nat k) where
  index : Fin k
  free : Nat
  basis : Basis (q index) (width.get index) free
  widths : Vector Nat k
  size_eq : ∀ i, widths.get i = if i = index then free else width.get i

def cutWidth (width : Vector Nat k) (i : Fin k) (free : Nat) (j : Fin k) := do
  let yes ← Prim.equal j i
  Prim.branch yes (fun _ => Prim.ret free) (fun _ => Prim.read width j)

theorem cutWidth_value (width : Vector Nat k) (i : Fin k) (free : Nat) (j : Fin k) :
    (cutWidth width i free j).1 = if j = i then free else width.get j := by
  change (Prim.branch (Prim.equal j i).1 _ _).1 = _
  by_cases h : j = i
  · rw [(Prim.equal_spec ..).mpr h,ite_eq_left h]; rfl
  · rw [Bool.eq_false_iff.mpr (fun y => h ((Prim.equal_spec ..).mp y)),ite_eq_right h]; rfl

def BlockCut.pack (width : Vector Nat k) (i : Fin k) (g : Family (q i) (width.get i)) :
    Prim (BlockCut q width) :=
  Prim.seqEq (Prim.tabulate k (cutWidth width i g.1)) fun widths eqn =>
    Prim.ret ⟨i,g.1,g.2,widths,fun j => eqn ▸ ((Prim.tabulate_get _ j).trans (cutWidth_value ..))⟩

theorem BlockCut.pack_cost (width : Vector Nat k) (i : Fin k) (g : Family (q i) (width.get i)) :
    (BlockCut.pack width i g).2 ≤ 2+k*8 := by
  change (Prim.tabulate k _).steps+0 ≤ _
  rw [Nat.add_zero]
  apply Prim.tabulate_cost _ 3
  intro j
  change 1+(Prim.branch (Prim.equal j i).1 _ _).steps ≤ _
  cases (Prim.equal j i).1 <;> exact of_decide_eq_true rfl

def finishCut (width : Vector Nat k) (i : Fin k) (ans : Option (Family (q i) (width.get i))) :
    Prim (Option (BlockCut q width)) := do
  let _ ← Prim.tag
  match ans with
  | none => return none
  | some g => Prim.seq (BlockCut.pack width i g) fun C => Prim.ret (some C)

def cutFamily (fields : ProductFields q) (width : Vector Nat k) (r : ProductRow q width.get) :
    Prim (Option (BlockCut q width)) := do
  let field ← fields.field r.1
  Prim.seqEq (Prim.read width r.1) fun w e => do
    let rs ← Prim.cons (cast (congrArg (Row (Scalar (q r.1))) e.symm) r.2) []
    let ans ← buildFamily field w rs
    finishCut width r.1 (cast (congrArg (fun n => Option (Family (q r.1) n)) e) ans)

theorem cutFamily_result (fields : ProductFields q) (width : Vector Nat k) (r : ProductRow q width.get) :
    (cutFamily fields width r).1 =
      (buildFamily (fields.field r.1).1 (width.get r.1) [r.2]).1.map (fun g => (BlockCut.pack width r.1 g).1) := by
  change (finishCut width r.1 (buildFamily (fields.field r.1).1 (width.get r.1) [r.2]).1).1 = _
  cases (buildFamily (fields.field r.1).1 (width.get r.1) [r.2]).1 <;> rfl

theorem cutFamily_cost (fields : ProductFields q) (width : Vector Nat k) (r : ProductRow q width.get) :
    (cutFamily fields width r).2 ≤ 5+60*(width.get r.1+1)^2+(2+k*8) := by
  let core := buildFamily (fields.field r.1).1 (width.get r.1) [r.2]
  have build : core.steps ≤ 60*(width.get r.1+1)^2 := buildFamily_cost _ _ _
  change 2+(1+(1+(core.steps+(finishCut width r.1 core.1).steps))) ≤ _
  cases core.1 with
  | none => change 2+(1+(1+(core.steps+1))) ≤ _; omega
  | some g =>
    have cost := BlockCut.pack_cost width r.1 g
    change 2+(1+(1+(core.steps+(1+((BlockCut.pack width r.1 g).steps+0))))) ≤ _
    omega

def BlockCut.expandAt (C : BlockCut q width) (F : ProductFields q) (x : ProductPoint q C.widths.get)
    (i : Fin k) : Prim (Block q width.get i) :=
  Prim.seqEq (Prim.equal i C.index) fun yes eqn => Prim.seq Prim.tag fun _ =>
    if h : yes = true then
      let e : i = C.index := (Prim.equal_spec ..).mp (eqn ▸ h)
      let s : C.widths.get C.index = C.free := (C.size_eq _).trans (ite_eq_left rfl)
      Prim.seq (x.block C.index) fun u => Prim.seq (F.field C.index) fun field =>
        Prim.seq (C.basis.eval field (u.cast s)) fun result => Prim.ret (e.symm ▸ result)
    else
      let ne : i ≠ C.index := fun e => h (eqn.trans ((Prim.equal_spec ..).mpr e))
      Prim.seq (x.block i) fun u => Prim.ret (u.cast ((C.size_eq i).trans (ite_eq_right ne)))

def BlockCut.expand (C : BlockCut q width) (F : ProductFields q) (x : ProductPoint q C.widths.get) :=
  ProductPoint.generate (C.expandAt F x)

theorem BlockCut.expand_at [∀ i, _root_.Fact (q i+1).Prime] (C : BlockCut q width) (F : ProductFields q)
    (exactF : ∀ i, (F.field i).1.Exact) (x : ProductPoint q C.widths.get) (i : Fin k) :
    (C.expand F x).1.value i =
      if e : i = C.index then e.symm ▸ C.basis.interpret
        ((x.block C.index).1.cast ((C.size_eq _).trans (ite_eq_left rfl))).get
      else ((x.block i).1.cast ((C.size_eq i).trans (ite_eq_right e))).get := by
  change (((ProductPoint.generate (C.expandAt F x)).1.block i).1).get = _
  rw [ProductPoint.generate_block]
  by_cases e : i = C.index
  · subst i
    rw [dite_eq_left rfl]
    unfold BlockCut.expandAt
    change (Prim.result (α := Block q width.get C.index) (if h : (Prim.equal C.index C.index).1 = true then _ else _)).get = _
    rw [dite_eq_left ((Prim.equal_spec ..).mpr rfl)]
    exact C.basis.eval_value (exactF C.index) _
  · rw [dite_eq_right e]
    unfold BlockCut.expandAt
    change (Prim.result (α := Block q width.get i) (if h : (Prim.equal i C.index).1 = true then _ else _)).get = _
    rw [dite_eq_right (fun h => e ((Prim.equal_spec ..).mp h))]
    rfl

theorem BlockCut.expand_cost (C : BlockCut q width) (F : ProductFields q) (x : ProductPoint q C.widths.get) :
    (C.expand F x).2 ≤ 2+k*((6+20*(width.get C.index+1)^2)+5) := by
  apply ProductPoint.generate_cost
  intro i
  unfold BlockCut.expandAt
  change 1+(1+Prim.steps (α := Block q width.get i) (if h : (Prim.equal i C.index).1 = true then _ else _)) ≤ _
  split
  next h =>
    let u := (x.block C.index).1.cast ((C.size_eq C.index).trans (ite_eq_left rfl))
    let field := (F.field C.index).1
    have b := C.basis.eval_cost field u
    change 1+(1+(2+(2+((C.basis.eval field u).steps+0)))) ≤ _
    omega
  next => change 1+(1+(2+0)) ≤ _; omega

theorem cutFamily_decreases [∀ i, _root_.Fact (q i+1).Prime] (fields : ProductFields q)
    (ok : ∀ i, (fields.field i).1.Exact) (width : Vector Nat k) (r : ProductRow q width.get)
    {C : BlockCut q width} (built : (cutFamily fields width r).1 = some C)
    (miss : ∃ x, ¬ PolyMixed.Accepts r x) : (∑ i, C.widths.get i) < ∑ i, width.get i := by
  rw [cutFamily_result] at built
  obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp built
  have member : g.model ∈ PolyGaussian.parametrize (width.get r.1) [r.2] := by
    rw [← buildFamily_value (ok r.1)]
    exact Option.mem_map_of_mem _ hg
  have strict : g.1 < width.get r.1 := by
    apply Nat.lt_of_le_of_ne g.2.dim_le
    intro eqn
    obtain ⟨x,no⟩ := miss
    obtain ⟨u,hu⟩ := PolyGaussian.full_dim_onto member eqn (x r.1)
    have sat := (PolyGaussian.range_spec (width.get r.1) [r.2] (x r.1)).mp ⟨g.model,member,u,hu⟩
    exact no (sat r.2 (List.mem_singleton_self _))
  let cut := (BlockCut.pack width r.1 g).1
  have atIndex (i) : cut.widths.get i = if i = r.1 then g.1 else width.get i := cut.size_eq i
  apply Finset.sum_lt_sum
  · intro i _
    rw [atIndex]; split
    next e => exact e ▸ strict.le
    next => rfl
  · exact ⟨r.1,Finset.mem_univ _,by rw [atIndex,ite_eq_left rfl]; exact strict⟩

/-- Relabel the finite indices of a mathematical tuple along a length equality. -/
def reindex {a b : Nat} (h : a = b) (x : Tuple α a) : Tuple α b := fun j => x (j.cast h.symm)

theorem reindex_get {a b : Nat} (h : a = b) (x : Vector α a) : (x.cast h).get = reindex h x.get := by
  cases h
  rfl

theorem reindex_cancel {a b : Nat} (h : a = b) (x : Tuple α b) :
    reindex h (reindex h.symm x) = x := by cases h; rfl

def BlockCut.map [∀ i, _root_.Fact (q i+1).Prime]
    (C : BlockCut q width) (x : Space (fun i => q i+1) C.widths.get) : Space (fun i => q i+1) width.get :=
  fun i => if e : i = C.index then e.symm ▸ C.basis.interpret
    (reindex ((C.size_eq _).trans (ite_eq_left rfl)) (x C.index))
  else reindex ((C.size_eq i).trans (ite_eq_right e)) (x i)

theorem BlockCut.expand_value [∀ i, _root_.Fact (q i+1).Prime] (C : BlockCut q width) (F : ProductFields q)
    (ok : ∀ i, (F.field i).1.Exact) (x : ProductPoint q C.widths.get) :
    (C.expand F x).1.value = C.map x.value := by
  funext i
  rw [C.expand_at F ok]
  unfold BlockCut.map
  split <;> simp only [reindex_get,ProductPoint.value]

theorem BlockCut.map_range [∀ i, _root_.Fact (q i+1).Prime] (C : BlockCut q width)
    (y : Space (fun i => q i+1) width.get) :
    (∃ x, C.map x = y) ↔ ∃ u, C.basis.interpret u = y C.index := by
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨reindex ((C.size_eq _).trans (ite_eq_left rfl)) (x C.index),?_⟩
    rw [BlockCut.map,dite_eq_left rfl]
  · rintro ⟨u,hu⟩
    let h := (C.size_eq C.index).trans (ite_eq_left rfl)
    let x (i : Fin k) : Tuple (Scalar (q i)) (C.widths.get i) :=
      if e : i = C.index then e.symm ▸ reindex h.symm u else
        reindex ((C.size_eq i).trans (ite_eq_right e)).symm (y i)
    refine ⟨x,funext fun i => ?_⟩
    by_cases e : i = C.index
    · subst i
      simp only [BlockCut.map,x,dite_eq_left rfl,reindex_cancel]
      exact hu
    · simp only [BlockCut.map,x,dite_eq_right e,reindex_cancel]

theorem cutFamily_range [∀ i, _root_.Fact (q i+1).Prime] (fields : ProductFields q)
    (ok : ∀ i, (fields.field i).1.Exact) (width : Vector Nat k) (r : ProductRow q width.get)
    (y : Space (fun i => q i+1) width.get) :
    (∃ C ∈ (cutFamily fields width r).1, ∃ x, C.map x = y) ↔ Accepts r y := by
  rw [cutFamily_result]
  have range := PolyGaussian.range_spec (width.get r.1) [r.2] (y r.1)
  rw [← buildFamily_value (ok r.1)] at range
  have eqn : Satisfies [r.2] (y r.1) ↔ Accepts r y := by simp [Satisfies,Accepts]
  rw [← eqn,← range]
  constructor
  · rintro ⟨C,hC,hx⟩
    obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp hC
    exact ⟨g.model,Option.mem_map_of_mem _ hg,((BlockCut.pack width r.1 g).1.map_range y).mp hx⟩
  · rintro ⟨G,hG,u,hu⟩
    obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp hG
    exact ⟨_,Option.mem_map_of_mem _ hg,((BlockCut.pack width r.1 g).1.map_range y).mpr ⟨u,hu⟩⟩

/-- The newest cut is expanded first. Each earlier back-substitution
receives a materialized vector and executes once per query. -/
inductive CutHistory (q : Fin k → Nat) (start : Vector Nat k) : Vector Nat k → Type where
  | initial : CutHistory q start start
  | extend : CutHistory q start w → (C : BlockCut q w) → CutHistory q start C.widths

def CutHistory.expand {start current : Vector Nat k} (F : ProductFields q) :
    CutHistory q start current → ProductPoint q current.get → Prim (ProductPoint q start.get)
  | .initial, x => Prim.seq Prim.tag fun _ => Prim.ret x
  | .extend older C, x => Prim.seq Prim.tag fun _ => Prim.seq (C.expand F x) fun y =>
      Prim.call fun _ => older.expand F y

def CutHistory.map [∀ i, _root_.Fact (q i+1).Prime] {start current : Vector Nat k} :
    CutHistory q start current → Space (fun i => q i+1) current.get → Space (fun i => q i+1) start.get
  | .initial, x => x
  | .extend older C, x => older.map (C.map x)

theorem BlockCut.map_heap [∀ i, _root_.Fact (q i+1).Prime] (C : BlockCut q w)
    (x y z : Space (fun i => q i+1) C.widths.get) :
    C.map (x-y+z) = C.map x - C.map y + C.map z := by
  funext i
  by_cases hi : i = C.index
  · subst i
    simp only [BlockCut.map,Pi.add_apply,Pi.sub_apply]
    exact C.basis.interpret_heap _ _ _
  · simp only [BlockCut.map,dite_eq_right hi,Pi.add_apply,Pi.sub_apply]
    rfl

theorem CutHistory.map_heap [∀ i, _root_.Fact (q i+1).Prime] (H : CutHistory q start current)
    (x y z : Space (fun i => q i+1) current.get) :
    H.map (x-y+z) = H.map x - H.map y + H.map z := by
  induction H with
  | initial => rfl
  | extend older C ih => rw [CutHistory.map,C.map_heap,ih]; rfl

theorem BlockCut.map_local [∀ i, _root_.Fact (q i+1).Prime] (C : BlockCut q w)
    (i : Fin k) {x y : Space (fun i => q i+1) C.widths.get} (h : x i = y i) :
    C.map x i = C.map y i := by
  by_cases hi : i = C.index
  · subst i; simp only [BlockCut.map,h]
  · simp only [BlockCut.map,dite_eq_right hi,h]

theorem CutHistory.map_local [∀ i, _root_.Fact (q i+1).Prime] (H : CutHistory q start current)
    (i : Fin k) {x y : Space (fun i => q i+1) current.get} (h : x i = y i) :
    H.map x i = H.map y i := by
  induction H with
  | initial => exact h
  | extend older C ih => exact ih (C.map_local i h)

theorem CutHistory.expand_value [∀ i, _root_.Fact (q i+1).Prime] {start current : Vector Nat k}
    (F : ProductFields q) (ok : ∀ i, (F.field i).1.Exact) (H : CutHistory q start current) (x : ProductPoint q current.get) :
    (H.expand F x).1.value = H.map x.value := by
  induction H with
  | initial => rfl
  | extend older C ih =>
    change (older.expand F (C.expand F x).1).1.value = older.map (C.map x.value)
    rw [ih,C.expand_value F ok]

theorem CutHistory.width_le {start current : Vector Nat k} (H : CutHistory q start current) (i : Fin k) :
    current.get i ≤ start.get i := by
  induction H with
  | initial => rfl
  | extend older C ih =>
    rw [C.size_eq]
    split
    next e => subst i; exact C.basis.dim_le.trans ih
    next => exact ih

def CutHistory.length {start current : Vector Nat k} : CutHistory q start current → Nat
  | .initial => 0
  | .extend older _ => older.length+1

def expandBound (k N : Nat) := 2+(2+k*((6+20*(N+1)^2)+5))

theorem CutHistory.expand_cost {start current : Vector Nat k} (F : ProductFields q)
    (H : CutHistory q start current) (x : ProductPoint q current.get) (N : Nat) (cap : ∀ i, start.get i ≤ N) :
    (H.expand F x).2 ≤ 1+H.length*expandBound k N := by
  induction H with
  | initial => simp [CutHistory.expand,Prim.seq,Prim.ret,Prim.tag,CutHistory.length]
  | extend older C ih =>
    let y := (C.expand F x).1
    have old := ih y
    have width := (older.width_le C.index).trans (cap C.index)
    have bound : (C.expand F x).2+2 ≤ expandBound k N := by
      unfold expandBound
      rw [Nat.add_comm 2 (_+_)]
      exact Nat.add_le_add_right ((C.expand_cost F x).trans (by gcongr)) 2
    change 1+((C.expand F x).steps+(1+(older.expand F y).steps)) ≤ 1+(older.length+1)*expandBound k N
    rw [Nat.succ_mul]
    omega

end ZhukCSP.StoredGaussian

namespace ZhukCSP.Stored

open Search PolyCoordinate PolyIrreducibility StoredGaussian

/-- A scalar reading from one variable, in the order of its prime block. -/
structure FieldColumn (n d p : Nat) where
  variableIndex : Fin n
  digits : Vector (StoredGaussian.Scalar p) d

def FieldColumn.scalar (c : FieldColumn n d p) : PolyCoordinate.Scalar n d (p+1) :=
  ⟨c.variableIndex,c.digits.get⟩

def sameWord (a b : Nat) : Prim Bool :=
  Prim.equal (n := max a b+1) ⟨a,Nat.lt_succ_of_le (le_max_left ..)⟩ ⟨b,Nat.lt_succ_of_le (le_max_right ..)⟩

theorem sameWord_spec (a b : Nat) : (sameWord a b).1 = true ↔ a = b := by
  rw [sameWord,Prim.equal_spec,Fin.mk.injEq]

def readColumn (v : Fin n) (p : Nat) (c : PolyPreprocess.Column d) : Prim (FieldColumn n d p) :=
  Prim.seqEq (Prim.add p 1) fun modulus hm =>
    Prim.seq (Prim.tabulate d fun a => Prim.seq (Prim.read c.residues a) fun raw =>
      Prim.seqEq (Prim.modulo raw modulus) fun val hv =>
        Prim.ret (⟨val,by rw [hv]; change raw % modulus < p+1; rw [hm]; exact Nat.mod_lt _ (Nat.zero_lt_succ _)⟩ : Fin (p+1))) fun digits =>
      Prim.ret ⟨v,digits⟩

def columnModel (v : Fin n) (p : Nat) (c : PolyPreprocess.Column d) : FieldColumn n d p :=
  ⟨v,Vector.ofFn (fun a => (c.residues.get a : StoredGaussian.Scalar p))⟩

theorem readColumn_value (v : Fin n) (p : Nat) (c : PolyPreprocess.Column d) :
    (readColumn v p c).1 = columnModel v p c := by
  apply congrArg (FieldColumn.mk v)
  apply Vector.ext
  intro a ha
  let i : Fin d := ⟨a,ha⟩
  change (Prim.tabulate d _).1.get i = (Vector.ofFn _).get i
  erw [Prim.tabulate_get,get_ofFn]
  rfl

theorem readColumn_cost (v : Fin n) (p : Nat) (c : PolyPreprocess.Column d) :
    (readColumn v p c).2 ≤ 1+(2+d*7) := by
  change 1+((Prim.tabulate d _).steps+0) ≤ _
  exact Nat.add_le_add_left (Prim.tabulate_cost _ 2 (fun _ => Nat.le_refl 2)) 1

def localBlock (v : Fin n) (p : Nat) (cols : PolyPreprocess.ChartData d) :=
  Prim.seq (filterStored (fun c => Prim.seq (Prim.add p 1) (sameWord c.modulus)) cols)
    (Prim.mapList (readColumn v p))

theorem localBlock_value (v : Fin n) (p : Nat) (cols : PolyPreprocess.ChartData d) :
    (localBlock v p cols).1 = (cols.filter (fun c => c.modulus == p+1)).map (columnModel v p) := by
  change (Prim.mapList _ _).1 = _
  rw [Prim.mapList_result,filterStored_value]
  exact List.map_congr_left (fun c _ => readColumn_value v p c)

def localBlockBound (d w : Nat) := (1+w*(2+5))+(1+w*((1+(2+d*7))+4))

theorem localBlock_cost (v : Fin n) (p : Nat) (cols : PolyPreprocess.ChartData d) :
    (localBlock v p cols).2 ≤ localBlockBound d cols.length := by
  let test (c : PolyPreprocess.Column d) := Prim.seq (Prim.add p 1) (sameWord c.modulus)
  let kept := (filterStored test cols).1
  have len : kept.length ≤ cols.length := by
    change (filterStored test cols).1.length ≤ _
    rw [filterStored_value]; exact List.length_filter_le ..
  have a := filterStored_cost test cols 2 (fun _ => Nat.le_refl 2)
  have b := Prim.mapList_cost (readColumn v p) kept _ (readColumn_cost v p)
  change (filterStored test cols).steps+(Prim.mapList (readColumn v p) kept).steps ≤ _
  apply Nat.add_le_add a (b.trans _)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ len) 1

/-- Assemble a scalar block from the active fibres in variable and column
order. Its length is obtained from the materialized vector. -/
def chartBlock (tree : LookupTree (Fin d) (FibreData d)) (D : Board n d Bool) (p : Nat) :=
  let atVar (v : Fin n) := Prim.seq (readFibre tree D v) fun leaf => localBlock v p leaf.chart
  Prim.seq (flattenBefore atVar n (Nat.le_refl _) []) packList

def chartBlockModel (C : PolyPreprocess.Catalog d) (D : Search.State n d) (p : Nat) :=
  (List.finRange n).flatMap (fun v =>
    ((PolyPreprocess.columnsAt C.charts D v).filter (fun c => c.modulus == p+1)).map (columnModel v p))

theorem chartBlock_value (C : PolyPreprocess.Catalog d) (D : Board n d Bool) (p : Nat) :
    (chartBlock (prepareFibre C) D p).1.data.toList = chartBlockModel C (domainSet D) p := by
  change (packList _).1.data.toList = _
  rw [packList_value,flattenBefore_value]
  simp only [List.take_of_length_le List.length_finRange.le,List.append_nil]
  apply List.flatMap_congr
  intro v _
  change (localBlock v p (readFibre (prepareFibre C) D v).1.chart).1 = _
  rw [readFibre_spec,localBlock_value]

theorem chartBlock_width (C : PolyPreprocess.Catalog d) (D : Board n d Bool) (p : Nat) :
    (chartBlock (prepareFibre C) D p).1.count ≤ n*chartWidth C := by
  let perVar (v : Fin n) := ((PolyPreprocess.columnsAt C.charts (domainSet D) v).filter
    (fun c => c.modulus == p+1)).map (columnModel v p)
  have per (v : Fin n) : (perVar v).length ≤ chartWidth C := by
    unfold perVar
    rw [List.length_map]
    exact (List.length_filter_le ..).trans (Finset.le_sup (f := fun U =>
      ((PolyPreprocess.chartLookup C.charts U).getD []).length) (Finset.mem_univ _))
  have sum (xs : List (Fin n)) : (xs.flatMap perVar).length ≤ xs.length*chartWidth C := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons a xs ih =>
      simpa only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
        using Nat.add_le_add (per a) ih
  have len := congrArg List.length (chartBlock_value C D p)
  rw [Vector.length_toList] at len
  rw [len]
  unfold chartBlockModel
  simpa only [perVar,List.length_finRange] using sum (List.finRange n)

def chartBlockBound (n d w : Nat) :=
  1+n*(((1+d*6)+localBlockBound d w)+(1+w*3)+4)+(2+(n*w)*4)

theorem chartBlock_cost (C : PolyPreprocess.Catalog d) (D : Board n d Bool) (p : Nat) :
    (chartBlock (prepareFibre C) D p).2 ≤ chartBlockBound n d (chartWidth C) := by
  let atVar (v : Fin n) := Prim.seq (readFibre (prepareFibre C) D v) fun leaf => localBlock v p leaf.chart
  let raw := flattenBefore atVar n (Nat.le_refl _) []
  have width v : (readFibre (prepareFibre C) D v).1.chart.length ≤ chartWidth C := by
    rw [readFibre_spec]
    exact Finset.le_sup (f := fun U => ((PolyPreprocess.chartLookup C.charts U).getD []).length) (Finset.mem_univ _)
  have a v : (atVar v).steps ≤ (1+d*6)+localBlockBound d (chartWidth C) := by
    apply Nat.add_le_add (readFibre_cost C D v) ((localBlock_cost v p _).trans _)
    unfold localBlockBound
    gcongr <;> exact width _
  have b v : (atVar v).1.length ≤ chartWidth C := by
    change (localBlock v p _).1.length ≤ _
    rw [localBlock_value,List.length_map]
    exact (List.length_filter_le ..).trans (width v)
  have flat := flattenBefore_cost atVar n (Nat.le_refl _) [] _ _ a b
  have len : raw.1.length ≤ n*chartWidth C := by
    have same := congrArg List.length (packList_value raw.1)
    rw [Vector.length_toList] at same
    rw [← same]
    exact chartBlock_width C D p
  exact Nat.add_le_add flat ((packList_cost _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) 2))

def scalarEqual (x y : StoredGaussian.Scalar p) := Prim.equal (n := p+1) x y

theorem scalarEqual_spec (x y : StoredGaussian.Scalar p) : (scalarEqual x y).1 = true ↔ x = y :=
  Prim.equal_spec x y

def maskTest (cols : Vector (FieldColumn n d p) w) (mask : Fin w → Prim Bool)
    (x : Vector (StoredGaussian.Scalar p) w) (z : Point n d) :=
  Prim.seq (Prim.length cols) fun size =>
    Prim.allBelow (fun j => Prim.whenTrue (mask j) fun _ =>
      Prim.seq (Prim.read cols j) fun col => Prim.whenTrue (Prim.equal col.variableIndex z.1) fun _ => do
        let value ← Prim.read col.digits z.2
        let target ← Prim.read x j
        scalarEqual value target) size.val (Nat.le_of_eq size.property)

theorem maskTest_spec (cols : Vector (FieldColumn n d p) w) (mask : Fin w → Prim Bool)
    (x : Vector (StoredGaussian.Scalar p) w) (z : Point n d) :
    (maskTest cols mask x z).1 = true ↔ ∀ j, (mask j).1 = true →
      (cols.get j).variableIndex = z.1 → (cols.get j).digits.get z.2 = x.get j := by
  change (Prim.allBelow _ cols.toArray.size (Nat.le_of_eq cols.size_toArray)).1 = true ↔ _
  erw [Prim.allBelow_spec]
  simp only [cols.size_toArray,Fin.is_lt,true_implies,Prim.whenTrue_spec]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _
  change (Prim.whenTrue (Prim.equal _ _) _).1 = true ↔ _
  rw [Prim.whenTrue_spec,Prim.equal_spec]
  exact imp_congr_right fun _ => scalarEqual_spec _ _

theorem maskTest_cost (cols : Vector (FieldColumn n d p) w) (mask : Fin w → Prim Bool)
    (x : Vector (StoredGaussian.Scalar p) w) (z : Point n d) (B : Nat) (h : ∀ j, (mask j).2 ≤ B) :
    (maskTest cols mask x z).2 ≤ 2+w*((B+8)+5) := by
  let cell (j : Fin w) := Prim.whenTrue (mask j) fun _ =>
    Prim.seq (Prim.read cols j) fun col => Prim.whenTrue (Prim.equal col.variableIndex z.1) fun _ => do
      let a ← Prim.read col.digits z.2
      let b ← Prim.read x j
      scalarEqual a b
  have c (j) : (cell j).2 ≤ B+8 := by
    let col := cols.get j
    let matchValue := Prim.whenTrue (Prim.equal col.variableIndex z.1) fun _ => do
      let a ← Prim.read col.digits z.2
      let b ← Prim.read x j
      scalarEqual a b
    have inner : matchValue.steps ≤ 5 := Prim.whenTrue_cost _ _
    have outer : (cell j).steps ≤ (mask j).steps+1+(1+matchValue.steps) := Prim.whenTrue_cost _ _
    have hj := h j
    omega
  have bound := Prim.allBelow_cost cell cols.toArray.size cols.size_toArray.le (B+8) c
  change 1+(Prim.allBelow cell cols.toArray.size _).steps ≤ _
  simp only [cols.size_toArray] at bound ⊢
  omega

def maskBoard (cols : Vector (FieldColumn n d p) w) (mask : Vector Bool w) (x : Vector (StoredGaussian.Scalar p) w) :=
  board n d (maskTest cols (Prim.read mask) x)

theorem maskBoard_value (cols : Vector (FieldColumn n d p) w) (mask : Vector Bool w)
    (x : Vector (StoredGaussian.Scalar p) w) :
    (fun v a => (atCell (maskBoard cols mask x).1 (v,a)).1) =
      selectMask (fun j => (cols.get j).scalar) (selected mask) x.get := by
  funext v a
  apply Bool.eq_iff_iff.mpr
  rw [maskBoard,at_board,maskTest_spec,selectMask,decide_eq_true_iff]
  simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

def maskBoardBound (n d w : Nat) := boardBound n d (2+w*14)

theorem maskBoard_cost (cols : Vector (FieldColumn n d p) w) (mask : Vector Bool w)
    (x : Vector (StoredGaussian.Scalar p) w) : (maskBoard cols mask x).2 ≤ maskBoardBound n d w :=
  board_cost _ _ (fun z => maskTest_cost cols (Prim.read mask) x z 1 (fun _ => Nat.le_refl 1))

/-- The component worker sees the original rows and the actual restricted board. -/
def componentQuery (colours : List (Fin d)) (q : Frame n d) (u : Fin n)
    (cols : Vector (FieldColumn n d p) w) (child : Frame n d → Prim Bool) : MaskedQuery p w :=
  fun mask x => Prim.seq (maskBoard cols mask x) fun A =>
    checkTuple colours q.rows q.dom A u (fun E => child {q with dom := E})

theorem componentQuery_value (q : Frame n d) (u : Fin n) (cols : Vector (FieldColumn n d p) w)
    (child : Frame n d → Prim Bool) (sub : Subsolver n d)
    (agree : ∀ E, (child {q with dom := E}).1 = sub (network q.rows) (domainSet E))
    (mask : Vector Bool w) (x : Vector (StoredGaussian.Scalar p) w) :
    (componentQuery (List.finRange d) q u cols child mask x).1 =
      PolyCheckTuple.check sub (network q.rows) (domainSet q.dom)
        (selectMask (fun j => (cols.get j).scalar) (selected mask) x.get) u := by
  change (checkTuple _ _ _ _ _ _).1 = _
  rw [checkTuple_agrees _ _ _ _ sub _ agree,maskBoard_value]

def componentQueryBound (n m d k r w child : Nat) :=
  maskBoardBound n d w+(2+d*(3+(componentBound n m d k r+(1+child))+6))

theorem componentQuery_cost (q : Frame n d) (u : Fin n) (cols : Vector (FieldColumn n d p) w)
    (child : Frame n d → Prim Bool) (cap : Bounded q.rows k r) (B : Nat)
    (bound : ∀ E, (child {q with dom := E}).2 ≤ B) (mask : Vector Bool w) (x : Vector (StoredGaussian.Scalar p) w) :
    (componentQuery (List.finRange d) q u cols child mask x).2 ≤ componentQueryBound n q.rowCount d k r w B :=
  Nat.add_le_add (maskBoard_cost cols mask x) (checkTuple_cost _ _ _ _ _ cap B bound)

def componentEquations (colours : List (Fin d)) (q : Frame n d) (u : Fin n)
    (cols : Vector (FieldColumn n d p) w) (F : FieldBook p) (child : Frame n d → Prim Bool) :=
  learnRows F (componentQuery colours q u cols child)

theorem componentEquations_value [_root_.Fact (p+1).Prime] {F : FieldBook p} (ok : F.Exact)
    (q : Frame n d) (u : Fin n) (cols : Vector (FieldColumn n d p) w)
    (child : Frame n d → Prim Bool) (sub : Subsolver n d)
    (agree : ∀ E, (child {q with dom := E}).1 = sub (network q.rows) (domainSet E)) :
    (componentEquations (List.finRange d) q u cols F child).1 =
      findEquations (fun j => (cols.get j).scalar) sub (network q.rows) (domainSet q.dom) u :=
  learnRows_value ok _ _ (componentQuery_value q u cols child sub agree)

theorem componentEquations_spec [_root_.Fact (p+1).Prime] {F : FieldBook p} (ok : F.Exact)
    (q : Frame n d) (u : Fin n) (cols : Vector (FieldColumn n d p) w)
    (child : Frame n d → Prim Bool) (sub : Subsolver n d)
    (agree : ∀ E, (child {q with dom := E}).1 = sub (network q.rows) (domainSet E))
    (split : PolyNonlinked.canSplit (network q.rows) (domainSet q.dom) u = true)
    (heap : HeapClosed (image (fun j => (cols.get j).scalar) (network q.rows) (domainSet q.dom)))
    (calls : ∀ I y a, (u,a) ∈ domainSet q.dom →
      let E := PolyCheckTuple.part (network q.rows) (domainSet q.dom) (selectMask (fun j => (cols.get j).scalar) I y) (u,a)
      sub (network q.rows) E = true ↔ Sat (network q.rows) E) (x : Points (p+1) w) :
    (∃ rs ∈ (componentEquations (List.finRange d) q u cols F child).1, Gaussian.Satisfies rs x) ↔
      x ∈ image (fun j => (cols.get j).scalar) (network q.rows) (domainSet q.dom) := by
  rw [componentEquations_value ok q u cols child sub agree]
  exact findEquations_spec _ _ _ _ _ split heap calls x

theorem componentEquations_cost (F : FieldBook p) (q : Frame n d) (u : Fin n)
    (cols : Vector (FieldColumn n d p) w) (child : Frame n d → Prim Bool) (cap : Bounded q.rows k r)
    (B : Nat) (bound : ∀ E, (child {q with dom := E}).2 ≤ B) :
    (componentEquations (List.finRange d) q u cols F child).2 ≤
      learnRowsBound p w (componentQueryBound n q.rowCount d k r w B) :=
  learnRows_cost _ _ _ (componentQuery_cost q u cols child cap B bound)

abbrev ChartEntry (n d : Nat) (ps : Vector Nat b) (i : Fin b) := Sized (FieldColumn n d (ps.get i))

structure ChartSlots (n d : Nat) (ps : Vector Nat b) where
  entries : Vector ((i : Fin b) × ChartEntry n d ps i) b
  tag : ∀ i, (entries.get i).1 = i

def ChartSlots.block {ps : Vector Nat b} (slots : ChartSlots n d ps) (i : Fin b) : Prim (ChartEntry n d ps i) :=
  Prim.seqEq (Prim.readOperand slots.entries i) fun e h =>
    Prim.ret (cast (congrArg (ChartEntry n d ps) ((congrArg Sigma.fst h).trans (slots.tag i))) e.2)

def ChartSlots.generate {ps : Vector Nat b} (f : ∀ i, Prim (ChartEntry n d ps i)) : Prim (ChartSlots n d ps) :=
  let cell i := Prim.seq (f i) fun val => Prim.ret (Sigma.mk i val)
  Prim.seqEq (Prim.tabulate b cell) fun slots h =>
    Prim.ret ⟨slots,fun i => by rw [h,Prim.tabulate_get]; rfl⟩

theorem ChartSlots.generate_block {ps : Vector Nat b} (f : ∀ i, Prim (ChartEntry n d ps i)) (i : Fin b) :
    ((ChartSlots.generate f).1.block i).1 = (f i).1 := by
  let slots := (ChartSlots.generate f).1
  have hit : slots.entries.get i = ⟨i,(f i).1⟩ := Prim.tabulate_get .. 
  have unpack (e : Sigma (ChartEntry n d ps)) (he : e = Sigma.mk i (f i).1) :
      cast (congrArg (ChartEntry n d ps) (congrArg Sigma.fst he)) e.2 = (f i).1 := by subst e; rfl
  exact unpack _ hit

theorem ChartSlots.generate_cost {ps : Vector Nat b} (f : ∀ i, Prim (ChartEntry n d ps i)) (B : Nat)
    (h : ∀ i, (f i).2 ≤ B) : (ChartSlots.generate f).2 ≤ 2+b*(B+5) := by
  change (Prim.tabulate b _).steps+0 ≤ _
  exact Prim.tabulate_cost _ B (fun i => h i)

structure MixedChart (n d : Nat) (ps : Vector Nat b) where
  slots : ChartSlots n d ps
  widths : Vector Nat b
  sizes : ∀ i, (slots.block i).1.count = widths.get i

def ChartSlots.finish {ps : Vector Nat b} (slots : ChartSlots n d ps) : Prim (MixedChart n d ps) :=
  let size (i : Fin b) := Prim.seq (slots.block i) fun s => Prim.seq (Prim.length s.data) fun len => Prim.ret len.val
  Prim.seqEq (Prim.tabulate b size) fun w eqn => Prim.ret ⟨slots,w,fun i => by
    rw [eqn,Prim.tabulate_get]
    exact (slots.block i).1.data.size_toArray.symm⟩

def MixedChart.columns {ps : Vector Nat b} (C : MixedChart n d ps) (i : Fin b) :
    Prim (Vector (FieldColumn n d (ps.get i)) (C.widths.get i)) :=
  Prim.seqEq (C.slots.block i) fun s e => Prim.ret (s.data.cast ((congrArg Sized.count e).trans (C.sizes i)))

def blockAtPrime (ps : Vector Nat b) (tree : LookupTree (Fin d) (FibreData d)) (D : Board n d Bool)
    (i : Fin b) : Prim (ChartEntry n d ps i) :=
  Prim.seqEq (Prim.read ps i) fun p h => Prim.seq (chartBlock tree D p) fun s =>
    Prim.ret (cast (congrArg (fun l => Sized (FieldColumn n d l)) h) s)

def mixedChart (ps : Vector Nat b) (tree : LookupTree (Fin d) (FibreData d)) (D : Board n d Bool) :=
  Prim.seq (ChartSlots.generate (blockAtPrime ps tree D)) ChartSlots.finish

theorem mixedChart_columns (ps : Vector Nat b) (C : PolyPreprocess.Catalog d) (D : Board n d Bool) (i : Fin b) :
    (((mixedChart ps (prepareFibre C) D).1.columns i).1).toList =
      chartBlockModel C (domainSet D) (ps.get i) := by
  let f := blockAtPrime ps (prepareFibre C) D
  let s := (ChartSlots.generate f).1
  change (s.block i).1.data.toList = _
  rw [show (s.block i).1 = _ from ChartSlots.generate_block f i]
  exact chartBlock_value C D (ps.get i)

theorem mixedChart_width (ps : Vector Nat b) (C : PolyPreprocess.Catalog d) (D : Board n d Bool) (i : Fin b) :
    (mixedChart ps (prepareFibre C) D).1.widths.get i ≤ n*chartWidth C := by
  let f := blockAtPrime ps (prepareFibre C) D
  let chart := (mixedChart ps (prepareFibre C) D).1
  rw [← chart.sizes i]
  change (((ChartSlots.generate f).1.block i).1).count ≤ _
  rw [ChartSlots.generate_block]
  exact chartBlock_width C D (ps.get i)

theorem mixedChart_cost (ps : Vector Nat b) (C : PolyPreprocess.Catalog d) (D : Board n d Bool) :
    (mixedChart ps (prepareFibre C) D).2 ≤ (2+b*((1+chartBlockBound n d (chartWidth C))+5))+(2+b*8) := by
  apply Nat.add_le_add (ChartSlots.generate_cost _ _ _)
  · change (Prim.tabulate b _).steps+0 ≤ _
    exact Prim.tabulate_cost _ 3 (fun _ => Nat.le_refl 3)
  · intro i
    exact Nat.add_le_add_left (chartBlock_cost C D (ps.get i)) 1

variable {ps : Vector Nat b}

def MixedChart.scalars (C : MixedChart n d ps) (i : Fin b) (j : Fin (C.widths.get i)) :=
  ((C.columns i).1.get j).scalar

def MixedChart.pin (C : MixedChart n d ps) (D : Board n d Bool) (x : ProductPoint ps.get C.widths.get) :=
  board n d fun z => Prim.both (atCell D z) fun _ =>
    Prim.every b fun i => do
      let cols ← C.columns i
      let values ← x.block i
      maskTest cols (fun _ => Prim.ret true) values z

theorem MixedChart.pin_mem (C : MixedChart n d ps) (D : Board n d Bool) (x : ProductPoint ps.get C.widths.get)
    (z : Point n d) : z ∈ domainSet (C.pin D x).1 ↔ z ∈ domainSet D ∧
      ∀ i j, (C.scalars i j).variableIndex = z.1 → (C.scalars i j).read z.2 = x.value i j := by
  rw [domain_mem,MixedChart.pin,at_board,Prim.both_spec,← domain_mem,Prim.every_spec]
  apply and_congr_right'
  apply forall_congr'
  intro i
  change (maskTest _ (fun _ => Prim.ret true) _ z).1 = true ↔ _
  rw [maskTest_spec]
  simp only [Prim.ret,true_implies]
  rfl

theorem MixedChart.pin_image (C : MixedChart n d ps) (D : Board n d Bool) (qs : Input n d)
    (x : ProductPoint ps.get C.widths.get) :
    Sat qs (domainSet (C.pin D x).1) ↔ x.value ∈ solutionImage C.scalars qs (domainSet D) := by
  constructor
  · rintro ⟨s,dom,rows⟩
    have mem v := (C.pin_mem D x (v,s v)).mp (dom v)
    exact ⟨s,⟨fun v => (mem v).1,rows⟩,funext fun i => funext fun j => (mem _).2 i j rfl⟩
  · rintro ⟨s,⟨dom,rows⟩,labs⟩
    refine ⟨s,fun v => (C.pin_mem D x _).mpr ⟨dom v,?_⟩,rows⟩
    intro i j eqn
    change (C.scalars i j).variableIndex = v at eqn
    subst v
    exact congrFun (congrFun labs i) j

def chartPinBound (n d b W : Nat) := boardBound n d (3+(1+b*((4+(2+W*13))+5)))

theorem MixedChart.pin_cost (C : MixedChart n d ps) (D : Board n d Bool) (x : ProductPoint ps.get C.widths.get)
    (W : Nat) (width : ∀ i, C.widths.get i ≤ W) : (C.pin D x).2 ≤ chartPinBound n d b W := by
  apply board_cost
  intro z
  apply (Prim.both_cost _ _).trans
  apply Nat.add_le_add_left
  apply Prim.every_cost
  intro i
  change 2+(2+(maskTest (C.columns i).1 (fun _ => Prim.ret true) (x.block i).1 z).steps) ≤ _
  rw [← Nat.add_assoc]
  apply Nat.add_le_add_left
  exact (maskTest_cost _ _ _ _ 0 (fun _ => Nat.le_refl 0)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (width i)) 2)

def MixedChart.test (C : MixedChart n d ps) (F : ProductFields ps.get) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (child : Frame n d → Prim Bool) (q : Frame n d)
    (x : ProductPoint ps.get width.get) := do
  let point ← H.expand F x
  let dom ← C.pin q.dom point
  Prim.call fun _ => child {q with dom := dom}

theorem MixedChart.test_spec [∀ i, _root_.Fact (ps.get i+1).Prime] (C : MixedChart n d ps) (F : ProductFields ps.get)
    (ok : ∀ i, (F.field i).1.Exact) {width : Vector Nat b} (H : CutHistory ps.get C.widths width)
    (child : Frame n d → Prim Bool) (q : Frame n d)
    (correct : ∀ u, (child {q with dom := (C.pin q.dom u).1}).1 = true ↔ Sat (network q.rows) (domainSet (C.pin q.dom u).1))
    (x : ProductPoint ps.get width.get) :
    (C.test F H child q x).1 = true ↔ H.map x.value ∈ solutionImage C.scalars (network q.rows) (domainSet q.dom) := by
  change (child {q with dom := (C.pin q.dom (H.expand F x).1).1}).1 = true ↔ _
  rw [correct,C.pin_image,H.expand_value F ok]

theorem MixedChart.test_cost (C : MixedChart n d ps) (F : ProductFields ps.get) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (child : Frame n d → Prim Bool) (q : Frame n d)
    (W B : Nat) (cap : ∀ i, C.widths.get i ≤ W) (bound : ∀ E, (child {q with dom := E}).2 ≤ B)
    (x : ProductPoint ps.get width.get) :
    (C.test F H child q x).2 ≤ (1+H.length*expandBound b W)+(chartPinBound n d b W+(1+B)) :=
  Nat.add_le_add (H.expand_cost F x W cap) (Nat.add_le_add (C.pin_cost _ _ W cap) (Nat.add_le_add_left (bound _) 1))

def zeroProduct (ps widths : Vector Nat b) : Prim (ProductPoint ps.get widths.get) :=
  ProductPoint.generate fun i => Prim.seqEq (Prim.read widths i) fun w e =>
    Prim.seq (constantPoint w (zeroDigit (ps.get i))) fun x => Prim.ret (x.cast e)

theorem zeroProduct_value (ps widths : Vector Nat b) :
    (zeroProduct ps widths).1.value = 0 := by
  funext i
  change ((ProductPoint.generate _).1.block i).1.get = _
  rw [ProductPoint.generate_block]
  exact constantPoint_get .. 

theorem zeroProduct_cost (ps widths : Vector Nat b) (N : Nat) (cap : ∀ i, widths.get i ≤ N) :
    (zeroProduct ps widths).2 ≤ 2+b*((1+(2+N*5))+5) := by
  apply ProductPoint.generate_cost
  intro i
  exact Nat.add_le_add_left ((constantPoint_cost (widths.get i) _).trans (by gcongr; exact cap i)) 1

def unitInProduct {width : Vector Nat b} (zero : ProductPoint ps.get width.get) (i : Fin b) (j : Fin (width.get i)) :=
  Prim.seqEq (Prim.read width i) fun w ew => Prim.seqEq (Prim.read ps i) fun p ep =>
    Prim.seq (unitPoint (n := w) p (j.cast ew.symm)) fun v =>
      zero.replace i (cast (congrArg (fun l => Vector (StoredGaussian.Scalar l) (width.get i)) ep) (v.cast ew))

theorem unitInProduct_value [∀ i, _root_.Fact (ps.get i+1).Prime] {width : Vector Nat b}
    (zero : ProductPoint ps.get width.get) (hz : zero.value = 0) (i : Fin b) (j : Fin (width.get i)) :
    (unitInProduct zero i j).1.value = PolyMixed.unitAt i j := by
  change (zero.replace i (unitPoint (ps.get i) j).1).1.value = _
  rw [replace_value,unitPoint_get,hz]
  funext l
  by_cases e : l = i
  · subst l; simp [PolyMixed.unitAt,Function.update_self]
  · simp [PolyMixed.unitAt,Function.update_of_ne e,Pi.single_eq_of_ne e]

theorem unitInProduct_cost {width : Vector Nat b} (zero : ProductPoint ps.get width.get)
    (i : Fin b) (j : Fin (width.get i)) :
    (unitInProduct zero i j).2 ≤ 1+(1+((2+width.get i*7)+(2+b*8))) :=
  Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (unitPoint_cost _ _) (replace_cost _ _ _)) 1) 1

def blockProbes {width : Vector Nat b} (zero : ProductPoint ps.get width.get) (i : Fin b) :=
  Prim.seqEq (Prim.read width i) fun w h =>
    Prim.seq (indices w) (Prim.mapList (fun j => unitInProduct zero i (j.cast h)))

theorem blockProbes_value [∀ i, _root_.Fact (ps.get i+1).Prime] {width : Vector Nat b}
    (z : ProductPoint ps.get width.get) (hz : z.value = 0) (i : Fin b) :
    (blockProbes z i).1.map ProductPoint.value = (List.finRange (width.get i)).map (PolyMixed.unitAt i) := by
  change ((Prim.mapList (unitInProduct z i) (indices (width.get i)).1).1.map _) = _
  rw [Prim.mapList_result,indices_value,List.map_map]
  exact List.map_congr_left fun j _ => unitInProduct_value z hz i j

theorem blockProbes_length {width : Vector Nat b} (z : ProductPoint ps.get width.get) (i : Fin b) :
    (blockProbes z i).1.length = width.get i := by
  change (Prim.mapList (unitInProduct z i) (indices (width.get i)).1).1.length = _
  rw [Prim.mapList_result,List.length_map,indices_value,List.length_finRange]

def blockProbesBound (N b : Nat) := 1+((1+N*9)+(1+N*((1+(1+((2+N*7)+(2+b*8))))+4)))

theorem blockProbes_cost {width : Vector Nat b} (z : ProductPoint ps.get width.get) (i : Fin b) (N : Nat)
    (cap : width.get i ≤ N) : (blockProbes z i).2 ≤ blockProbesBound N b := by
  have poss := indices_cost (width.get i)
  have bs := Prim.mapList_cost (unitInProduct z i) (indices (width.get i)).1 _ (unitInProduct_cost z i)
  rw [indices_value,List.length_finRange] at bs
  change 1+((indices (width.get i)).steps+(Prim.mapList _ (indices (width.get i)).1).steps) ≤ _
  rw [indices_value]
  exact (Nat.add_le_add_left (Nat.add_le_add poss bs) 1).trans (by unfold blockProbesBound; gcongr)

def parameterProbes (ps width : Vector Nat b) := do
  let z ← zeroProduct ps width
  let units ← flattenBefore (blockProbes z) b (Nat.le_refl _) []
  Prim.cons z units

theorem parameterProbes_value (ps width : Vector Nat b) [∀ i, _root_.Fact (ps.get i+1).Prime] :
    (parameterProbes ps width).1.map ProductPoint.value = PolyMixed.probes (fun i => ps.get i+1) width.get := by
  let z := (zeroProduct ps width).1
  change z.value :: ((flattenBefore (blockProbes z) b _ []).1.map _) = _
  rw [zeroProduct_value,flattenBefore_value]
  simp only [List.take_of_length_le List.length_finRange.le,List.append_nil,List.map_flatMap,PolyMixed.probes]
  apply congrArg (List.cons _)
  exact List.flatMap_congr fun i _ => blockProbes_value z (zeroProduct_value ..) i

def parameterProbesBound (b N : Nat) := (2+b*((1+(2+N*5))+5))+(1+b*(blockProbesBound N b+(1+N*3)+4))+1

theorem parameterProbes_cost (ps width : Vector Nat b) (N : Nat) (cap : ∀ i, width.get i ≤ N) :
    (parameterProbes ps width).2 ≤ parameterProbesBound b N := by
  let z := (zeroProduct ps width).1
  have a := zeroProduct_cost ps width N cap
  have f := flattenBefore_cost (blockProbes z) b (Nat.le_refl _) ([] : List (ProductPoint ps.get width.get))
    (blockProbesBound N b) N (fun i => blockProbes_cost z i N (cap i)) (fun i => (blockProbes_length z i).le.trans (cap i))
  change (zeroProduct ps width).steps+((flattenBefore (blockProbes z) b _ []).steps+1) ≤ _
  unfold parameterProbesBound
  omega

def parameterMiss {width : Vector Nat b} (points : List (ProductPoint ps.get width.get))
    (test : ProductPoint ps.get width.get → Prim Bool) := findStored (fun x => Prim.seq (test x) Prim.negate) points

theorem parameterMiss_value [∀ i, _root_.Fact (ps.get i+1).Prime] (width : Vector Nat b)
    (test : ProductPoint ps.get width.get → Prim Bool) (pred : PolyMixed.Space (fun i => ps.get i+1) width.get → Bool)
    (agree : ∀ u, (test u).1 = pred u.value) :
    (parameterMiss (parameterProbes ps width).1 test).1.map ProductPoint.value = PolyMixed.firstMiss pred := by
  rw [parameterMiss,findStored_result,PolyMixed.firstMiss,← parameterProbes_value,List.find?_map]
  congr 2
  funext x
  exact congrArg (!·) (agree x)

/-- Recover the equation of a crucial linked network and retain the
back-substitution for the next round. All probes use the supplied child. -/
def MixedChart.linkedCut (C : MixedChart n d ps) (F : ProductFields ps.get) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (child : Frame n d → Prim Bool) (q : Frame n d)
    (t : ProductPoint ps.get width.get) : Prim (Option (BlockCut ps.get width)) := do
  let order ← indices b
  let row ← discoverRow F order t (C.test F H child q)
  let _ ← Prim.tag
  match row with
  | none => return none
  | some r => cutFamily F width r

theorem MixedChart.linkedCut_value [∀ i, _root_.Fact (ps.get i+1).Prime]
    (C : MixedChart n d ps) (F : ProductFields ps.get) (ok : ∀ i, (F.field i).1.Exact) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (child : Frame n d → Prim Bool) (q : Frame n d)
    (test : PolyMixed.Space (fun i => ps.get i+1) width.get → Bool)
    (agree : ∀ x, (C.test F H child q x).1 = test x.value) (t : ProductPoint ps.get width.get) :
    (C.linkedCut F H child q t).1 = (PolyMixed.discover test t.value).bind (fun r => (cutFamily F width r).1) := by
  let query := C.test F H child q
  let row := (discoverRow F (indices b).1 t query).1
  have e : row = PolyMixed.discover test t.value := by
    change (discoverRow F (indices b).1 t query).1 = _
    rw [indices_value]
    exact discoverRow_value F ok t query test agree
  rw [← e]
  change (match row with | none => Prim.ret none | some r => cutFamily F width r).1 = _
  cases row <;> rfl

theorem MixedChart.linkedCut_spec [∀ i, _root_.Fact (ps.get i+1).Prime]
    (C : MixedChart n d ps) (F : ProductFields ps.get) (ok : ∀ i, (F.field i).1.Exact) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (child : Frame n d → Prim Bool) (q : Frame n d)
    (test : PolyMixed.Space (fun i => ps.get i+1) width.get → Bool)
    (agree : ∀ x, (C.test F H child q x).1 = test x.value)
    (distinct : Function.Injective (fun i => ps.get i+1))
    (t : ProductPoint ps.get width.get) (miss : test t.value = false)
    (shape : (∀ x, test x = false) ∨ ∃ (p : Nat) (_ : p.Prime)
      (f : PolyMixed.Space (fun i => ps.get i+1) width.get →+ ZMod p) (rhs : ZMod p),
        Function.Surjective f ∧ ∀ x, test x = true ↔ f x = rhs) :
    match (C.linkedCut F H child q t).1 with
    | none => ∀ x, test x = false
    | some cut => (∀ y, (∃ x, cut.map x = y) ↔ test y = true) ∧ (∑ i, cut.widths.get i) < ∑ i, width.get i := by
  rw [C.linkedCut_value F ok H child q test agree t]
  have result := PolyMixed.discover_spec distinct test t.value miss shape
  cases e : PolyMixed.discover test t.value with
  | none => rw [e] at result; exact result
  | some r =>
    rw [e] at result
    simp only [Option.bind_some]
    cases build : (cutFamily F width r).1 with
    | none =>
      intro y
      have range := cutFamily_range F ok width r y
      rw [build] at range
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨_,bad,_⟩ := range.mpr ((result y).mpr h)
      contradiction
    | some cut =>
      refine ⟨fun y => ?_,cutFamily_decreases F ok width r build ⟨t.value,fun h => Bool.noConfusion (miss.symm.trans ((result _).mp h))⟩⟩
      have range := cutFamily_range F ok width r y
      simpa only [build,Option.mem_some_iff,exists_eq_left'] using range.trans (result y)

def linkedCutBound (b P W B : Nat) :=
  (1+b*9)+(1+b*((2+(2+recoveryBound P W ((2+b*8)+(1+B)))+(2+W*9)+1)+4))+1+
    (5+60*(W+1)^2+(2+b*8))

theorem MixedChart.linkedCut_cost (C : MixedChart n d ps) (F : ProductFields ps.get) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (child : Frame n d → Prim Bool) (q : Frame n d)
    (P W B : Nat) (pr : ∀ i, ps.get i ≤ P) (cap : ∀ i, C.widths.get i ≤ W) (bound : ∀ E, (child {q with dom := E}).2 ≤ B)
    (t : ProductPoint ps.get width.get) :
    (C.linkedCut F H child q t).2 ≤ linkedCutBound b P W ((1+H.length*expandBound b W)+(chartPinBound n d b W+(1+B))) := by
  let query := C.test F H child q
  let rows := discoverRow F (List.finRange b) t query
  have cur i := (H.width_le i).trans (cap i)
  have a := indices_cost b
  have learn := discoverRow_cost F t query P W _ pr cur (C.test_cost F H child q W B cap bound)
  change (indices b).steps+((discoverRow F (indices b).1 t query).steps+(1+(match (discoverRow F (indices b).1 t query).1 with
    | none => Prim.ret none | some r => cutFamily F width r).steps)) ≤ _
  rw [indices_value]
  change rows.steps ≤ _ at learn
  change _+(rows.steps+(1+(match rows.1 with | none => Prim.ret none | some r => cutFamily F width r).steps)) ≤ _
  unfold linkedCutBound
  cases rows.1 with
  | none => change _+(rows.steps+(1+0)) ≤ _; omega
  | some r =>
    have fit := (cutFamily_cost F width r).trans (show _ ≤ 5+60*(W+1)^2+(2+b*8) by gcongr; exact cur _)
    change _+(rows.steps+(1+(cutFamily F width r).steps)) ≤ _
    omega

open Gaussian

def fieldDot (F : FieldBook p) (r : Row (StoredGaussian.Scalar p) w) (x : Vector (Fin (p+1)) w) :=
  sumPrefix F (fun i => do
    let a ← Prim.read r.coeff i
    let b ← Prim.read x i
    lookup F.times a b) w (Nat.le_refl _)

theorem fieldDot_value [_root_.Fact (p+1).Prime] {F : FieldBook p} (ok : F.Exact)
    (r : Row (StoredGaussian.Scalar p) w) (x : Vector (Fin (p+1)) w) :
    (fieldDot F r x).1 = r.dot x.get := by
  erw [fieldDot,sumPrefix_value ok]
  exact Finset.sum_congr rfl fun i _ => ok.2.2.1 _ _

theorem fieldDot_cost (F : FieldBook p) (r : Row (StoredGaussian.Scalar p) w) (x : Vector (Fin (p+1)) w) :
    (fieldDot F r x).2 ≤ 1+w*10 := sumPrefix_cost _ _ _ _ 4 (fun _ => Nat.le_refl 4)

def sampleDot {start width : Vector Nat b} (F : ProductFields ps.get) (H : CutHistory ps.get start width)
    (i : Fin b) (r : Row (StoredGaussian.Scalar (ps.get i)) (start.get i)) (x : ProductPoint ps.get width.get) := do
  let y ← H.expand F x
  let block ← y.block i
  let field ← F.field i
  fieldDot field r block

theorem sampleDot_value [∀ i, _root_.Fact (ps.get i+1).Prime] {start width : Vector Nat b}
    (F : ProductFields ps.get) (ok : ∀ i, (F.field i).1.Exact) (H : CutHistory ps.get start width)
    (i : Fin b) (r : Row (StoredGaussian.Scalar (ps.get i)) (start.get i)) (x : ProductPoint ps.get width.get) :
    (sampleDot F H i r x).1 = r.dot (H.map x.value i) := by
  change (fieldDot _ r _).1 = _
  erw [fieldDot_value (ok i)]
  exact congrArg r.dot (congrFun (H.expand_value F ok x) i)

def sampleBound (b W depth : Nat) := (1+depth*expandBound b W)+(2+(2+(1+W*10)))

theorem sampleDot_cost {start width : Vector Nat b} (F : ProductFields ps.get) (H : CutHistory ps.get start width)
    (i : Fin b) (r : Row (StoredGaussian.Scalar (ps.get i)) (start.get i)) (x : ProductPoint ps.get width.get)
    (W : Nat) (cap : ∀ i, start.get i ≤ W) : (sampleDot F H i r x).2 ≤ sampleBound b W H.length := by
  unfold sampleBound
  apply Nat.add_le_add (H.expand_cost F x W cap)
  apply Nat.add_le_add_left; apply Nat.add_le_add_left
  exact (fieldDot_cost ..).trans (by gcongr; exact cap i)

/-- Pull an equation back to the surviving parameter coordinates. The row at
the origin is evaluated once and shared by every coefficient calculation. -/
def pullBlock {start width : Vector Nat b} (F : ProductFields ps.get) (H : CutHistory ps.get start width)
    (i : Fin b) (r : Row (StoredGaussian.Scalar (ps.get i)) (start.get i)) :
    Prim (Row (StoredGaussian.Scalar (ps.get i)) (width.get i)) := do
  let field ← F.field i
  let zero ← zeroProduct ps width
  let base ← sampleDot F H i r zero
  let coeff ← Prim.seqEq (Prim.read width i) fun w e =>
    Prim.seq (Prim.tabulate w fun j => do
      let x ← unitInProduct zero i (j.cast e)
      let val ← sampleDot F H i r x
      lookup field.minus val base) fun v => Prim.ret (v.cast e)
  let rhs ← Prim.load r.rhs
  let target ← lookup field.minus rhs base
  return ⟨coeff,target⟩

theorem pullBlock_value [∀ i, _root_.Fact (ps.get i+1).Prime] {start width : Vector Nat b}
    (F : ProductFields ps.get) (ok : ∀ i, (F.field i).1.Exact) (H : CutHistory ps.get start width)
    (i : Fin b) (r : Row (StoredGaussian.Scalar (ps.get i)) (start.get i)) :
    let f x := r.dot (H.map x i)
    (pullBlock F H i r).1 = ⟨Vector.ofFn (fun j => f (PolyMixed.unitAt i j) - f 0),r.rhs - f 0⟩ := by
  let z := (zeroProduct ps width).1
  let base := (sampleDot F H i r z).1
  have atZero : base = r.dot (H.map 0 i) := (sampleDot_value F ok H i r z).trans (by rw [show z.value = 0 from zeroProduct_value ..])
  have cells (j : Fin (width.get i)) : (sampleDot F H i r (unitInProduct z i j).1).1 = r.dot (H.map (PolyMixed.unitAt i j) i) := by
    rw [sampleDot_value F ok,unitInProduct_value z (zeroProduct_value ..)]
  apply congrArg₂ Row.mk
  · apply Vector.ext
    intro j hj
    change (Prim.tabulate _ _).1.get ⟨j,hj⟩ = (Vector.ofFn _).get ⟨j,hj⟩
    erw [Prim.tabulate_get,get_ofFn]
    exact ((ok i).2.1 _ _).trans (congrArg₂ (·-·) (cells ⟨j,hj⟩) atZero)
  · exact ((ok i).2.1 _ _).trans (congrArg (r.rhs - ·) atZero)

theorem pullBlock_iff [∀ i, _root_.Fact (ps.get i+1).Prime] {start width : Vector Nat b}
    (F : ProductFields ps.get) (ok : ∀ i, (F.field i).1.Exact) (H : CutHistory ps.get start width)
    (i : Fin b) (r : Row (StoredGaussian.Scalar (ps.get i)) (start.get i)) (x : PolyMixed.Space (fun i => ps.get i+1) width.get) :
    (pullBlock F H i r).1.dot (x i) = (pullBlock F H i r).1.rhs ↔ r.dot (H.map x i) = r.rhs := by
  rw [pullBlock_value F ok]
  let h (u : PolyMixed.Space (fun i => ps.get i+1) width.get) := r.dot (H.map u i)
  have heap (a b c) : h (a-b+c) = h a-h b+h c := by
    simp only [h,H.map_heap,Row.dot,Pi.add_apply,Pi.sub_apply,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  let f : PolyMixed.Space (fun i => ps.get i+1) width.get →+ StoredGaussian.Scalar (ps.get i) :=
    { toFun := fun u => h u - h 0
      map_zero' := sub_self _
      map_add' := by intro a b; have law := heap a 0 b; rw [sub_zero] at law; rw [law]; abel }
  let g := (f.comp (AddMonoidHom.single (fun j => Tuple (StoredGaussian.Scalar (ps.get j)) (width.get j)) i)).toZModLinearMap (ps.get i+1)
  change (functionalRow g 0).dot (x i) = r.rhs - h 0 ↔ h x = r.rhs
  rw [dot_functionalRow]
  change h (Pi.single i (x i)) - h 0 = r.rhs - h 0 ↔ h x = r.rhs
  rw [sub_left_inj]
  have loc : H.map (Pi.single i (x i)) i = H.map x i := H.map_local i (Pi.single_eq_same ..)
  rw [show h (Pi.single i (x i)) = h x from congrArg r.dot loc]

def pullBound (b W depth : Nat) :=
  2+(2+b*((1+(2+W*5))+5))+sampleBound b W depth+
    (2+W*((1+(1+((2+W*7)+(2+b*8))))+sampleBound b W depth+2+5))+4

theorem pullBlock_cost {start width : Vector Nat b} (F : ProductFields ps.get) (H : CutHistory ps.get start width)
    (i : Fin b) (r : Row (StoredGaussian.Scalar (ps.get i)) (start.get i))
    (W : Nat) (cap : ∀ i, start.get i ≤ W) : (pullBlock F H i r).2 ≤ pullBound b W H.length := by
  let z := (zeroProduct ps width).1
  let field := (F.field i).1
  let sample := sampleDot F H i r
  let cell (j : Fin (width.get i)) := Prim.seq (unitInProduct z i j) fun x =>
    Prim.seq (sample x) fun a => lookup field.minus a (sample z).1
  have cur j := (H.width_le j).trans (cap j)
  have c j : (cell j).2 ≤ (1+(1+((2+W*7)+(2+b*8))))+sampleBound b W H.length+2 := by
    have u := (unitInProduct_cost z i j).trans (show _ ≤ 1+(1+((2+W*7)+(2+b*8))) by gcongr; exact cur i)
    have s := sampleDot_cost F H i r (unitInProduct z i j).1 W cap
    change (unitInProduct z i j).steps+((sampleDot F H i r (unitInProduct z i j).1).steps+2) ≤ _
    omega
  have vec := (Prim.tabulate_cost cell _ c).trans (show _ ≤ 2+W*((1+(1+((2+W*7)+(2+b*8))))+sampleBound b W H.length+2+5) by gcongr; exact cur i)
  have zero := zeroProduct_cost ps width W cur
  have base := sampleDot_cost F H i r z W cap
  change 2+((zeroProduct ps width).steps+((sampleDot F H i r z).steps+((1+((Prim.tabulate _ cell).steps+0))+(1+(2+0))))) ≤ _
  unfold pullBound; omega


inductive ComponentResult (α : Type) where
  | clear
  | empty
  | row (r : α)

def ComponentResult.Valid (inSet : X → Prop) (passes : α → X → Prop) (point : X) : ComponentResult α → Prop
  | .clear => inSet point
  | .empty => ∀ x, ¬ inSet x
  | .row r => ¬ passes r point ∧ ∀ x, inSet x → passes r x

def failsRow (F : FieldBook p) (x : Vector (StoredGaussian.Scalar p) n) (r : Row (StoredGaussian.Scalar p) n) := do
  let lhs ← fieldDot F r x
  let rhs ← Prim.load r.rhs
  flipped (Prim.equal lhs rhs)

theorem failsRow_spec [_root_.Fact (p+1).Prime] {F : FieldBook p} (ok : F.Exact)
    (x : Vector (StoredGaussian.Scalar p) n) (r : Row (StoredGaussian.Scalar p) n) :
    (failsRow F x r).1 = true ↔ r.dot x.get ≠ r.rhs := by
  change (flipped (Prim.equal (fieldDot F r x).1 r.rhs)).1 = true ↔ _
  erw [flipped_spec,Prim.equal_spec,fieldDot_value ok]
  rfl

def examineRows {start width : Vector Nat b} (F : ProductFields ps.get) (H : CutHistory ps.get start width)
    (i : Fin b) (old : ProductPoint ps.get start.get) (rs : Option (List (Row (StoredGaussian.Scalar (ps.get i)) (start.get i)))) :
    Prim (ComponentResult (ProductRow ps.get width.get)) := do
  let _ ← Prim.tag
  match rs with
  | none => return .empty
  | some rows =>
    let x ← old.block i
    let field ← F.field i
    let miss ← findStored (failsRow field x) rows
    let _ ← Prim.tag
    match miss with
    | none => return .clear
    | some r => Prim.seq (pullBlock F H i r) fun s => Prim.ret (.row ⟨i,s⟩)

theorem examineRows_spec [∀ i, _root_.Fact (ps.get i+1).Prime] {start width : Vector Nat b}
    (F : ProductFields ps.get) (ok : ∀ i, (F.field i).1.Exact) (H : CutHistory ps.get start width)
    (i : Fin b) (old : ProductPoint ps.get start.get) (t : PolyMixed.Space (fun i => ps.get i+1) width.get)
    (atPoint : old.value = H.map t) (rs : Option (List (Row (StoredGaussian.Scalar (ps.get i)) (start.get i)))) :
    ((examineRows F H i old rs).1).Valid (fun x => ∃ ls ∈ rs, Satisfies ls (H.map x i)) PolyMixed.Accepts t := by
  cases rs with
  | none => exact fun _ ⟨_,h,_⟩ => (Option.not_mem_none _ h).elim
  | some rows =>
    let check := failsRow (F.field i).1 (old.block i).1
    have spec r : (check r).1 = true ↔ r.dot (H.map t i) ≠ r.rhs := by
      rw [← atPoint]; exact failsRow_spec (ok i) _ r
    change ComponentResult.Valid _ _ _ (match (findStored check rows).1 with
      | none => Prim.ret (ComponentResult.clear (α := ProductRow ps.get width.get)) | some r => Prim.seq (pullBlock F H i r) (fun s => Prim.ret (ComponentResult.row ⟨i,s⟩))).1
    rw [findStored_result]
    cases pick : rows.find? (fun r => (check r).1) with
    | none =>
      refine ⟨rows,rfl,fun r hr => ?_⟩
      exact not_not.mp (fun no => (List.find?_eq_none.mp pick r hr) ((spec r).mpr no))
    | some r =>
      have bad := (spec r).mp (List.find?_some (p := fun s => (check s).1) pick)
      have atX x := pullBlock_iff F ok H i r x
      refine ⟨fun h => bad ((atX t).mp h),?_⟩
      rintro x ⟨ls,member,sat⟩
      cases member
      exact (atX x).mpr (sat r (List.mem_of_find?_eq_some pick))

def examineBound (b W depth : Nat) := 1+(2+(2+((1+W*(((1+W*10)+3)+4))+(1+pullBound b W depth))))

theorem examineRows_cost {start width : Vector Nat b} (F : ProductFields ps.get) (H : CutHistory ps.get start width)
    (i : Fin b) (old : ProductPoint ps.get start.get) (rs : Option (List (Row (StoredGaussian.Scalar (ps.get i)) (start.get i))))
    (W : Nat) (cap : ∀ i, start.get i ≤ W) (small : ∀ ls ∈ rs, ls.length ≤ W) :
    (examineRows F H i old rs).2 ≤ examineBound b W H.length := by
  unfold examineBound
  cases rs with
  | none => change 1+0 ≤ _; omega
  | some rows =>
    let check := failsRow (F.field i).1 (old.block i).1
    have c r : (check r).2 ≤ (1+W*10)+3 := by
      have h := (fieldDot_cost (F.field i).1 r (old.block i).1).trans (show _ ≤ 1+W*10 by gcongr; exact cap i)
      change (fieldDot _ _ _).steps+(1+2) ≤ _
      omega
    have find := (findStored_cost check rows _ c).trans (show _ ≤ 1+W*(((1+W*10)+3)+4) by gcongr; exact small rows rfl)
    change 1+(2+(2+((findStored check rows).steps+(1+(match (findStored check rows).1 with
      | none => Prim.ret (ComponentResult.clear (α := ProductRow ps.get width.get)) | some r => Prim.seq (pullBlock F H i r) (fun s => Prim.ret (ComponentResult.row (⟨i,s⟩ : ProductRow ps.get width.get)))).steps)))) ≤ _
    cases (findStored check rows).1 with
    | none => change 1+(2+(2+((findStored check rows).steps+(1+0)))) ≤ _; omega
    | some r => exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
        (Nat.add_le_add find (Nat.add_le_add_left (pullBlock_cost F H i r W cap) 1)) 2) 2) 1

def firstBlock (check : ι → Prim (ComponentResult α)) (order : List ι) :=
  Prim.listRec (fun _ => Prim.ret .clear) (fun i rest => do
    let item ← check i
    let _ ← Prim.tag
    match item with
    | .clear => rest ()
    | other => Prim.ret other) order

theorem firstBlock_spec (check : ι → Prim (ComponentResult α)) (order : List ι)
    (parts : ι → X → Prop) (passes : α → X → Prop) (t : X)
    (h : ∀ i, (check i).1.Valid (parts i) passes t) :
    (firstBlock check order).1.Valid (fun x => ∀ i ∈ order, parts i x) passes t := by
  induction order with
  | nil => exact fun _ h => (List.not_mem_nil h).elim
  | cons i is ih =>
    have a := h i
    change ComponentResult.Valid _ _ _ (match (check i).1 with
      | .clear => Prim.call fun _ => firstBlock check is | other => Prim.ret other).1
    cases eqn : (check i).1 with
    | clear =>
      rw [eqn] at a
      cases step : (firstBlock check is).1 with
      | clear =>
        rw [step] at ih
        change ComponentResult.Valid _ _ _ (firstBlock check is).1
        rw [step]
        exact fun j hj => (List.mem_cons.mp hj).elim (fun e => e ▸ a) (ih j)
      | empty =>
        rw [step] at ih
        change ComponentResult.Valid _ _ _ (firstBlock check is).1
        rw [step]
        exact fun x all => ih x (fun j hj => all j (List.mem_cons_of_mem _ hj))
      | row r =>
        rw [step] at ih
        change ComponentResult.Valid _ _ _ (firstBlock check is).1
        rw [step]
        exact ⟨ih.1,fun x all => ih.2 x (fun j hj => all j (List.mem_cons_of_mem _ hj))⟩
    | empty => rw [eqn] at a; exact fun x all => a x (all i List.mem_cons_self)
    | row r => rw [eqn] at a; exact ⟨a.1,fun x all => a.2 x (all i List.mem_cons_self)⟩

theorem firstBlock_cost (check : ι → Prim (ComponentResult α)) (order : List ι) (B : Nat)
    (h : ∀ i, (check i).2 ≤ B) : (firstBlock check order).2 ≤ 1+order.length*(B+3) := by
  induction order with
  | nil => simp [firstBlock,Prim.listRec,Prim.ret]
  | cons i is ih =>
    have a := h i
    rw [List.length_cons,Nat.succ_mul]
    change 1+((check i).steps+(1+(match (check i).1 with
      | .clear => Prim.call fun _ => firstBlock check is | other => Prim.ret other).steps)) ≤ _
    cases (check i).1 <;> simp only [Prim.ret,Prim.call] <;> omega


theorem ComponentResult.congr {U V : X → Prop} {passes : α → X → Prop} {t : X} {a : ComponentResult α}
    (equ : ∀ x, U x ↔ V x) (h : a.Valid U passes t) : a.Valid V passes t := by
  cases a with
  | clear => exact (equ _).mp h
  | empty => exact fun x hx => h x ((equ _).mpr hx)
  | row r => exact ⟨h.1,fun x hx => h.2 x ((equ _).mpr hx)⟩

def MixedChart.blockResult (C : MixedChart n d ps) (F : ProductFields ps.get) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (colours : List (Fin d)) (q : Frame n d)
    (root : Fin n) (child : Frame n d → Prim Bool) (old : ProductPoint ps.get C.widths.get) (i : Fin b) := do
  let field ← F.field i
  let cols ← C.columns i
  let rs ← componentEquations colours q root cols field child
  examineRows F H i old rs

theorem MixedChart.blockResult_spec [∀ i, _root_.Fact (ps.get i+1).Prime]
    (C : MixedChart n d ps) (F : ProductFields ps.get) (ok : ∀ i, (F.field i).1.Exact)
    {width : Vector Nat b} (H : CutHistory ps.get C.widths width) (q : Frame n d) (root : Fin n)
    (child : Frame n d → Prim Bool) (sub : Subsolver n d)
    (agree : ∀ E, (child {q with dom := E}).1 = sub (network q.rows) (domainSet E))
    (old : ProductPoint ps.get C.widths.get) (t : PolyMixed.Space (fun i => ps.get i+1) width.get)
    (atPoint : old.value = H.map t) (i : Fin b) :
    ((C.blockResult F H (List.finRange d) q root child old i).1).Valid
      (fun x => ∃ rs ∈ findEquations (C.scalars i) sub (network q.rows) (domainSet q.dom) root, Satisfies rs (H.map x i))
      PolyMixed.Accepts t := by
  let cols := (C.columns i).1
  let rs := (componentEquations (List.finRange d) q root cols (F.field i).1 child).1
  apply ComponentResult.congr _ (examineRows_spec F ok H i old t atPoint rs)
  intro x
  change (∃ ls ∈ (componentEquations _ _ _ _ _ _).1, _) ↔ _
  erw [componentEquations_value (ok i) q root cols child sub agree]
  rfl

def blockResultBound (n m d k r b p W depth child : Nat) :=
  2+2+learnRowsBound p W (componentQueryBound n m d k r W child)+examineBound b W depth

theorem MixedChart.blockResult_cost (C : MixedChart n d ps) (F : ProductFields ps.get) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (q : Frame n d) (root : Fin n) (child : Frame n d → Prim Bool)
    (old : ProductPoint ps.get C.widths.get) (i : Fin b) (cap : Bounded q.rows k r) (P W G : Nat)
    (moduli : ∀ j, ps.get j ≤ P) (widths : ∀ j, C.widths.get j ≤ W) (calls : ∀ E, (child {q with dom := E}).2 ≤ G) :
    (C.blockResult F H (List.finRange d) q root child old i).2 ≤ blockResultBound n q.rowCount d k r b P W H.length G := by
  let field := (F.field i).1
  let cols := (C.columns i).1
  let rs := componentEquations (List.finRange d) q root cols field child
  have count (ls) (h : ls ∈ rs.1) : ls.length ≤ W := (learnRows_count field _ h).trans (widths i)
  have sweep := componentEquations_cost field q root cols child cap G calls
  have uni : rs.steps ≤ learnRowsBound P W (componentQueryBound n q.rowCount d k r W G) := by
    apply sweep.trans
    unfold learnRowsBound scanBound probeBuildBound recoveryBound componentQueryBound maskBoardBound boardBound
    gcongr <;> first | exact widths i | exact moduli i
  have inspect := examineRows_cost F H i old rs.1 W widths count
  change 2+(2+(rs.steps+(examineRows F H i old rs.1).steps)) ≤ _
  unfold blockResultBound; omega

def MixedChart.nonlinked (C : MixedChart n d ps) (F : ProductFields ps.get) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (colours : List (Fin d)) (q : Frame n d) (root : Fin n)
    (child : Frame n d → Prim Bool) (t : ProductPoint ps.get width.get) := do
  let all ← board n d (fun _ => Prim.ret true)
  let live ← checkTuple colours q.rows q.dom all root (fun E => child {q with dom := E})
  Prim.branch live (fun _ => do
    let old ← H.expand F t
    let order ← indices b
    firstBlock (C.blockResult F H colours q root child old) order) (fun _ => Prim.ret .empty)

theorem MixedChart.nonlinked_spec [∀ i, _root_.Fact (ps.get i+1).Prime] (C : MixedChart n d ps)
    (F : ProductFields ps.get) (ok : ∀ i, (F.field i).1.Exact) {width : Vector Nat b} (H : CutHistory ps.get C.widths width)
    (q : Frame n d) (u : Fin n) (child : Frame n d → Prim Bool) (sub : Subsolver n d)
    (agree : ∀ E, (child {q with dom := E}).1 = sub (network q.rows) (domainSet E))
    (distinct : Function.Injective (fun i => ps.get i+1)) (split : PolyNonlinked.canSplit (network q.rows) (domainSet q.dom) u = true)
    (heap : HeapClosed (solutionImage C.scalars (network q.rows) (domainSet q.dom)))
    (calls : ∀ mask, UsesMask C.scalars mask → ∀ a, (u,a) ∈ domainSet q.dom →
      let E := PolyCheckTuple.part (network q.rows) (domainSet q.dom) mask (u,a)
      sub (network q.rows) E = true ↔ Sat (network q.rows) E)
    (t : ProductPoint ps.get width.get) :
    (C.nonlinked F H (List.finRange d) q u child t).1.Valid
      (fun x => H.map x ∈ solutionImage C.scalars (network q.rows) (domainSet q.dom)) PolyMixed.Accepts t.value := by
  let all := (board n d (fun _ => Prim.ret true)).1
  let live := (checkTuple (List.finRange d) q.rows q.dom all u (fun E => child {q with dom := E})).1
  let old := (H.expand F t).1
  let forms i := findEquations (C.scalars i) sub (network q.rows) (domainSet q.dom) u
  let part i (x : PolyMixed.Space (fun i => ps.get i+1) width.get) := ∃ rs ∈ forms i, Satisfies rs (H.map x i)
  have full : live = PolyCheckTuple.check sub (network q.rows) (domainSet q.dom) (fun _ _ => true) u := by
    apply (checkTuple_agrees _ _ _ _ sub _ agree).trans
    exact congrArg (fun p => PolyCheckTuple.check sub (network q.rows) (domainSet q.dom) p u)
      (funext fun v => funext fun a => at_board _ (v,a))
  have both x : (live = true ∧ ∀ i, part i x) ↔ H.map x ∈ solutionImage C.scalars (network q.rows) (domainSet q.dom) := by
    rw [full]; exact findMixed_queries C.scalars distinct sub _ _ u split heap calls (H.map x)
  change ComponentResult.Valid _ _ _ (Prim.branch live _ _).1
  cases active : live with
  | false =>
    exact fun x hx => Bool.noConfusion (active.symm.trans ((both x).mpr hx).1)
  | true =>
    change ComponentResult.Valid _ _ _ (firstBlock _ (indices b).1).1
    rw [indices_value]
    have each := firstBlock_spec (C.blockResult F H (List.finRange d) q u child old) (List.finRange b) part
      PolyMixed.Accepts t.value (C.blockResult_spec F ok H q u child sub agree old t.value (H.expand_value F ok t))
    apply ComponentResult.congr _ each
    intro x
    simp only [List.mem_finRange,true_implies]
    exact (and_iff_right active).symm.trans (both x)

def nonlinkedBound (n m d k r b P W depth child : Nat) :=
  boardBound n d 0+(2+d*(3+(componentBound n m d k r+(1+child))+6))+
    1+(1+depth*expandBound b W)+(1+b*9)+(1+b*(blockResultBound n m d k r b P W depth child+3))

theorem MixedChart.nonlinked_cost (C : MixedChart n d ps) (F : ProductFields ps.get) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (q : Frame n d) (u : Fin n) (child : Frame n d → Prim Bool)
    (t : ProductPoint ps.get width.get) (cap : Bounded q.rows k r) (P W G : Nat)
    (moduli : ∀ j, ps.get j ≤ P) (widths : ∀ j, C.widths.get j ≤ W) (calls : ∀ E, (child {q with dom := E}).2 ≤ G) :
    (C.nonlinked F H (List.finRange d) q u child t).2 ≤ nonlinkedBound n q.rowCount d k r b P W H.length G := by
  let full := board n d (fun _ => Prim.ret true)
  let check := checkTuple (List.finRange d) q.rows q.dom full.1 u (fun E => child {q with dom := E})
  let worker := C.blockResult F H (List.finRange d) q u child (H.expand F t).1
  have a : full.steps ≤ boardBound n d 0 := board_cost _ 0 (fun _ => Nat.le_refl 0)
  have checkCost := checkTuple_cost q.rows q.dom full.1 u _ cap G calls
  change check.steps ≤ _ at checkCost
  have expand := H.expand_cost F t W widths
  have scan := firstBlock_cost worker (indices b).1 _ (fun i => C.blockResult_cost F H q u child _ i cap P W G moduli widths calls)
  have length : (indices b).1.length = b := (congrArg List.length (indices_value b)).trans List.length_finRange
  rw [length] at scan
  have idx := indices_cost b
  change full.steps+(check.steps+(Prim.branch check.1 _ _).steps) ≤ _
  unfold nonlinkedBound
  cases check.1 with
  | false => change full.steps+(check.steps+(1+0)) ≤ _; omega
  | true =>
    change full.steps+(check.steps+(1+((H.expand F t).steps+((indices b).steps+(firstBlock worker (indices b).1).steps)))) ≤ _
    omega


end ZhukCSP.Stored
