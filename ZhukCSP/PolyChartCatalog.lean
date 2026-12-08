import ZhukCSP.PolyPreprocess

namespace ZhukCSP.PolyPreprocess

open PolyLinear

/-- A quotient table contains only natural numbers. One row per coordinate
stores its modulus and the residue attached to every template element. -/
structure Column (d : Nat) where
  modulus : Nat
  residues : Vector Nat d

abbrev ChartData (d : Nat) := List (Column d)

def labels (C : ChartData d) (a : Fin d) := C.map (fun col => col.residues.get a)

def ChartExact (w : Op (Fin d) m) (D : Finset (Fin d)) (C : ChartData d) : Prop :=
  ∃ (cl : IsSubuniverse (singleAlg w) (D : Set (Fin d))),
    C.length ≤ D.card ∧
    (∀ c ∈ C, c.modulus.Prime ∧ c.modulus ≤ D.card ∧ ∀ a ∈ D, c.residues.get a < c.modulus) ∧
    (∀ a b : ↥D, labels C a.val = labels C b.val ↔ (intersection (subOp cl)).r a b) ∧
    (∀ x : Fin C.length → Nat, (∀ i, x i < (C.get i).modulus) →
      ∃ a ∈ D, ∀ i, (C.get i).residues.get a = x i) ∧
    ∀ c ∈ C, ∀ t : Fin m → ↥D, c.residues.get (w (fun j => (t j).val)) =
      (∑ j, c.residues.get (t j).val) % c.modulus

theorem width_bound [Fintype A] (C : Chart (A := A) w) : Fintype.card C.I ≤ Fintype.card A := by
  classical
  let _ : ∀ i, Fact (C.p i).Prime := fun i => ⟨C.prime i⟩
  let unit (i : C.I) : ∀ j, ZMod (C.p j) := Pi.single i 1
  have inj : Function.Injective unit := by
    intro i j eqn; by_contra h
    have atI := congrFun eqn i
    simp [unit,h] at atI
  exact (Fintype.card_le_of_injective unit inj).trans (Fintype.card_le_of_surjective C.read C.onto)

theorem encode_chart {w : Op (Fin d) (m+2)} (hw : Idempotent w) (D : Finset (Fin d))
    (cl : IsSubuniverse (singleAlg w) (D : Set (Fin d))) (live : D.Nonempty) :
    ∃ C : ChartData d, ChartExact w D C := by
  classical
  let _ : Nonempty ↥D := ⟨⟨live.choose,live.choose_spec⟩⟩
  obtain ⟨Q,least⟩ := least_chart (w := subOp cl) (fun a => Subtype.ext (hw a.val))
  let _ : ∀ i, Fact (Q.p i).Prime := fun i => ⟨Q.prime i⟩
  let k := Fintype.card Q.I
  let e := (Fintype.equivFin Q.I).symm
  let col (i : Q.I) : Column d := ⟨Q.p i,Vector.ofFn (fun a => if h : a ∈ D then (Q.read ⟨a,h⟩ i).val else 0)⟩
  let C := List.ofFn (fun j : Fin k => col (e j))
  have val (i) (a : ↥D) : (col i).residues.get a.val = (Q.read a i).val := by
    change (Vector.ofFn _)[a.val.val] = _
    rw [Vector.getElem_ofFn]; exact dite_eq_left a.property
  have len : C.length = k := List.length_ofFn ..
  have get (i : Fin C.length) : C.get i = col (e (i.cast len)) := by simp [C,List.get_eq_getElem]; rfl
  have mem (c) : c ∈ C ↔ ∃ i, c = col i := by
    simp only [C,List.mem_ofFn]; constructor
    · rintro ⟨j,rfl⟩; exact ⟨_,rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨e.symm i,by simp⟩
  refine ⟨C,cl,len ▸ (show k ≤ D.card by simpa [k] using width_bound Q),?_,?_,?_,?_⟩
  · intro c hc; obtain ⟨i,rfl⟩ := (mem c).mp hc
    exact ⟨Q.prime i,by simpa [col,Chart.coord] using (Q.coord i).prime_le,fun a ha =>
      (val i ⟨a,ha⟩) ▸ ZMod.val_lt _⟩
  · intro a b; rw [← least]
    change _ ↔ Q.read a = Q.read b
    constructor
    · intro same; funext i; apply ZMod.val_injective
      have key := List.map_inj_left.mp same (col i) ((mem _).mpr ⟨i,rfl⟩)
      simpa only [val] using key
    · intro same; apply List.map_congr_left
      intro c hc; obtain ⟨i,rfl⟩ := (mem c).mp hc
      rw [val,val,same]
  · intro x bounds
    let u : ∀ i, ZMod (Q.p i) := fun i => x ((e.symm i).cast len.symm)
    obtain ⟨a,ha⟩ := Q.onto u
    refine ⟨a.val,a.property,fun i => ?_⟩
    have b := bounds i
    rw [get] at b ⊢
    rw [val,ha]
    dsimp only [u]
    simp only [Equiv.symm_apply_apply,Fin.cast_cast,Fin.cast_refl]
    exact ZMod.val_natCast_of_lt b
  · intro c hc t; obtain ⟨i,rfl⟩ := (mem c).mp hc
    change (col i).residues.get ((subOp cl t).val) = _
    rw [val,Q.law]
    simp only [val]
    rw [← ZMod.val_natCast (Q.p i)]
    simp

def chartLookup (rows : List (Finset (Fin d) × ChartData d)) (D : Finset (Fin d)) :=
  (rows.find? (fun row => row.1 == D)).map Prod.snd

/-- The entire chart catalog can be fixed once before reading an instance. -/
theorem exists_chart_catalog {w : Op (Fin d) (m+2)} (hw : Idempotent w) :
    ∃ rows : List (Finset (Fin d) × ChartData d), rows.length ≤ 2^d ∧
      ∀ D, ((∃ C, chartLookup rows D = some C) ↔
        D.Nonempty ∧ IsSubuniverse (singleAlg w) (D : Set (Fin d))) ∧
          ∀ C, chartLookup rows D = some C → ChartExact w D C := by
  classical
  let valid := fun D : Finset (Fin d) => D.Nonempty ∧ IsSubuniverse (singleAlg w) (D : Set (Fin d))
  let keys := Finset.univ.filter valid
  have available (x : ↥keys) := Finset.mem_filter.mp x.property |>.2
  choose data cert using fun x : ↥keys => encode_chart hw x.val (available x).2 (available x).1
  let rows := keys.attach.toList.map fun x => (x.val,data x)
  have hit (x : ↥keys) : chartLookup rows x.val = some (data x) := by
    unfold chartLookup
    cases eqn : rows.find? (fun row => row.1 == x.val) with
    | none =>
      have h := List.find?_eq_none.mp eqn (x.val,data x) (by simp [rows])
      simp at h
    | some r =>
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some eqn)
      have h : y = x := Subtype.ext (eq_of_beq (List.find?_some (p := fun row : Finset (Fin d) × ChartData d => row.1 == x.val) eqn))
      subst y; rfl
  have atKey {D C} (h : chartLookup rows D = some C) : ∃ x : ↥keys, x.val = D ∧ data x = C := by
    obtain ⟨r,found,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    have e : y.val = D := eq_of_beq
      (List.find?_some (p := fun row : Finset (Fin d) × ChartData d => row.1 == D) found)
    subst D; exact ⟨y,rfl,Option.some.inj ((hit y).symm.trans h)⟩
  refine ⟨rows,by simpa [rows] using (Finset.card_le_univ keys),fun D => ⟨⟨?_,?_⟩,?_⟩⟩
  · rintro ⟨_,h⟩; obtain ⟨x,rfl,_⟩ := atKey h; exact available x
  · rintro ⟨live,cl⟩
    exact ⟨_,hit ⟨D,Finset.mem_filter.mpr ⟨Finset.mem_univ _,live,cl⟩⟩⟩
  · intro C h; obtain ⟨x,rfl,rfl⟩ := atKey h; exact cert x

end ZhukCSP.PolyPreprocess
