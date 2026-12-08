import ZhukCSP.EquationRecovery

namespace ZhukCSP.PolyCoordinate

open Gaussian

variable {p n : Nat} [Fact p.Prime]

abbrev Points (p n : Nat) := Tuple (ZMod p) n
abbrev Oracle (p n : Nat) := Finset (Fin n) → Points p n → Bool

def Agree (S : Finset (Fin n)) (x y : Points p n) := ∀ i ∈ S, x i = y i

def Projects (U : Set (Points p n)) (S : Finset (Fin n)) (y : Points p n) :=
  ∃ x ∈ U, Agree S x y

def missAt (test : Points p n → Bool) := (0 :: (List.finRange n).map (fun i => Pi.single i 1)).find? (fun y => !test y)

theorem projection_shape (U : Set (Points p n)) (heap : HeapClosed U) (S : Finset (Fin n))
    (indep : ∀ y, Projects U S y) (j : Fin n) :
    (∀ y, Projects U (insert j S) y) ∨
    ∃ (f : Module.Dual (ZMod p) (Points p n)) (c : ZMod p),
      (∀ y, Projects U (insert j S) y ↔ f y = c) ∧
      ∀ x ∈ U, ∀ y ∈ U, Agree S x y → x j = y j := by
  let R (y : Points p n) (b : ZMod p) := ∃ x ∈ U, Agree S x y ∧ x j = b
  have total y : ∃ b, R y b := by obtain ⟨x,hx,matchS⟩ := indep y; exact ⟨_,x,hx,matchS,rfl⟩
  have same (y) : Projects U (insert j S) y ↔ R y (y j) := by
    constructor
    · rintro ⟨x,hx,h⟩; exact ⟨x,hx,fun i hi => h i (Finset.mem_insert_of_mem hi),h j (Finset.mem_insert_self ..)⟩
    · rintro ⟨x,hx,h,eq⟩; refine ⟨x,hx,fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi; exact eq; exact h i hi
  rcases prime_graph_or_full p R total (by
    rintro _ _ _ _ _ _ ⟨x,hx,ax,rfl⟩ ⟨y,hy,ay,rfl⟩ ⟨z,hz,az,rfl⟩
    exact ⟨x-y+z,heap _ hx _ hy _ hz,fun i hi => by simp [ax i hi,ay i hi,az i hi],rfl⟩) with full | ⟨g,c,graph⟩
  · exact Or.inl (fun y => (same y).mpr (full ..))
  · let f := LinearMap.proj (R := ZMod p) (φ := fun _ : Fin n => ZMod p) j - g.toZModLinearMap p
    refine Or.inr ⟨f,c,fun y => (same y).trans ((graph ..).trans ?_),fun x hx y hy eqn => ?_⟩
    · change y j = g y+c ↔ y j-g y = c
      constructor <;> intro h <;> linear_combination h
    · exact ((graph y _).mp ⟨x,hx,eqn,rfl⟩).trans (((graph y _).mp ⟨y,hy,fun _ _ => rfl,rfl⟩).symm)

/-- The basis probes certify fullness of a projection that is full or is
described by one scalar equation. The failed probe itself is retained. -/
theorem full_of_no_miss (test : Points p n → Bool) (h : missAt test = none)
    (shape : (∀ y, test y = true) ∨ ∃ (f : Module.Dual (ZMod p) (Points p n)) (c : ZMod p),
      ∀ y, test y = true ↔ f y = c) : ∀ y, test y = true := by
  rcases shape with full | ⟨f,c,eqn⟩
  · exact full
  · have yes y (mem : y ∈ 0 :: (List.finRange n).map (fun i => Pi.single i 1)) : test y = true := by
      simpa using List.find?_eq_none.mp h y mem
    have c0 : 0 = c := by simpa using (eqn _).mp (yes 0 (by simp))
    have zeros (i : Fin n) : f (Pi.single i 1) = 0 := ((eqn _).mp
      (yes _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)))).trans c0.symm
    intro y; apply (eqn _).mpr
    rw [← dot_functionalRow f 0 y]
    unfold Row.dot functionalRow
    have coeff (i : Fin n) : (Vector.ofFn (fun j => f (Pi.single j 1))).get i = 0 := by
      change (Vector.ofFn _)[i.val] = 0
      simpa only [Vector.getElem_ofFn] using zeros i
    simp [coeff,c0.symm]

end ZhukCSP.PolyCoordinate
