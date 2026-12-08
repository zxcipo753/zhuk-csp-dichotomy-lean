import ZhukCSP.PolyInitialBounds

namespace ZhukCSP.PolyPreprocess

/-- All nonuniform data are finite. The normalized operation is a vector
ordered by the base-d numeral of its argument tuple. -/
structure Catalog (d : Nat) where
  excessArity : Nat
  operation : Vector (Fin d) (d^(excessArity+2))
  cuts : List (Entry (Fin d))
  charts : List (Finset (Fin d) × ChartData d)

def Catalog.apply (C : Catalog d) : Op (Fin d) (C.excessArity+2) :=
  fun x => C.operation.get (finFunctionFinEquiv x)

structure Catalog.Valid (C : Catalog d) (T : Template S (Fin d)) : Prop where
  special : SpecialWNU C.apply
  poly : Poly T C.apply
  cutCount : C.cuts.length ≤ 2^d
  priority : ValidTable C.apply (lookup C.cuts)
  chartCount : C.charts.length ≤ 2^d
  coordinates : ∀ D, ((∃ cols, chartLookup C.charts D = some cols) ↔ D.Nonempty ∧
    IsSubuniverse (singleAlg C.apply) (D : Set (Fin d))) ∧
    ∀ cols, chartLookup C.charts D = some cols → ChartExact C.apply D cols

theorem catalog_for_special (T : Template S (Fin d)) {w : Op (Fin d) (m+2)}
    (poly : Poly T w) (hw : SpecialWNU w) : ∃ C : Catalog d, C.Valid T ∧ C.excessArity = m := by
  obtain ⟨cuts,len,sound,total⟩ := exists_catalog hw
  obtain ⟨charts,size,exactAt⟩ := exists_chart_catalog hw.1.2.1
  let C : Catalog d := ⟨m,Vector.ofFn (fun i => w (finFunctionFinEquiv.symm i)),cuts,charts⟩
  have op : C.apply = w := by
    funext x
    change (Vector.ofFn _)[(finFunctionFinEquiv x).val] = _
    rw [Vector.getElem_ofFn]
    exact congrArg w (finFunctionFinEquiv.symm_apply_apply x)
  refine ⟨C,⟨op.symm ▸ hw,op.symm ▸ poly,by simpa [C] using len,?_,by simpa [C] using size,?_⟩,rfl⟩
  · rw [op]; exact ⟨sound,total⟩
  · rw [op]; exact exactAt

/-- Select the normalized operation, priority cut table and all least
linear quotients before any variable set or constraint list is supplied. -/
theorem catalog_for_wnu (T : Template S (Fin d)) {w : Op (Fin d) m} (poly : Poly T w) (hw : IsWNU w) :
    ∃ C : Catalog d, C.Valid T := by
  obtain ⟨k,v,pv,sv⟩ := special_wnu_polymorphism poly hw
  match k with
  | 0 => have := sv.1.1; omega
  | 1 => have := sv.1.1; omega
  | k+2 => obtain ⟨C,h,_⟩ := catalog_for_special T pv sv; exact ⟨C,h⟩

/-- Reading the input domains chooses the corresponding finite charts.
Every value of every solution receives an initial parameter vector. -/
def Catalog.parameters (C : Catalog d) {T : Template S (Fin d)} (good : C.Valid T) {D : Search.State n d}
    (dom : DomainsClosed (fun _ => C.apply) D) (live : ∀ v, ∃ a, (v,a) ∈ D) :=
  initial dom (columnsAt C.charts D) (lookup_exact C.charts good.coordinates dom live)

theorem Catalog.parameters_sat (C : Catalog d) {T : Template S (Fin d)} (valid : C.Valid T) {D : Search.State n d}
    (dom : DomainsClosed (fun _ => C.apply) D) (live : ∀ v, ∃ a, (v,a) ∈ D) (qs : Search.Input n d) :
    (∃ x, (C.parameters valid dom live).Lifts qs x) ↔ Search.Sat qs D :=
  initial_sat dom _ _ qs

end ZhukCSP.PolyPreprocess
