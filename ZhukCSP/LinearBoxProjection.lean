import ZhukCSP.LinearIncidenceFactors

namespace ZhukCSP

/-- A closed subset saturated under a sum label descends to a coset in
the label group. Quotienting by its direction and translating its range
give an epimorphism with exactly the prescribed zero fiber. -/
theorem saturated_label_presentation [Finite X] [AddCommGroup G] {w : Op X (m+2)}
    {d : Nat} (hi : Idempotent (sumOp (K := G) (m+2))) (kill : ∀ z : G, d • z = 0)
    {f : X → G} (hom : AlgHom (singleAlg w) (singleAlg (sumOp (m+2))) f)
    {U : Set X} (sub : IsSubuniverse (singleAlg w) U) (ne : U.Nonempty)
    (sat : ∀ x y, f x = f y → x ∈ U → y ∈ U) :
    ∃ (H : Type) (_ : Fintype H) (_ : AddCommGroup H), Idempotent (sumOp (K := H) (m+2)) ∧
      (∀ z : H, d • z = 0) ∧ ∃ g : X → H, Function.Surjective g ∧
        AlgHom (singleAlg w) (singleAlg (sumOp (m+2))) g ∧ ∀ x, g x = 0 ↔ x ∈ U := by
  classical
  obtain ⟨a,ha⟩ := ne
  have heap : HeapClosed (f '' U) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    exact ⟨heapMinor w x y z,sub () _
      (Fin.forall_fin_succ.mpr ⟨hx,Fin.forall_fin_succ.mpr ⟨hz,fun _ => hy⟩⟩),sum_label_heap hi hom ..⟩
  have anchor : f a ∈ f '' U := ⟨a,ha,rfl⟩
  let B := heapDirection heap anchor
  let π := QuotientAddGroup.mk' B
  have hp : AlgHom (singleAlg (sumOp (m+2))) (singleAlg (sumOp (m+2))) π := fun _ x => map_sum π x Finset.univ
  have eqn (x) : π (f x) = π (f a) ↔ x ∈ U := by
    rw [← sub_eq_zero,← map_sub]
    apply (QuotientAddGroup.eq_zero_iff (N := B) _).trans
    apply (heap_coset_iff heap anchor _).symm.trans
    exact ⟨fun ⟨y,hy,e⟩ => sat y x e hy,fun hx => ⟨x,hx,rfl⟩⟩
  have onto : Function.Surjective π := QuotientAddGroup.mk_surjective
  have idem : Idempotent (sumOp (K := G ⧸ B) (m+2)) := by
    intro z; obtain ⟨b,rfl⟩ := onto z; exact (hp () (fun _ => b)).symm.trans (congrArg π (hi b))
  have killed (z : G ⧸ B) : d • z = 0 := by
    obtain ⟨b,rfl⟩ := onto z; rw [← map_nsmul,kill,map_zero]
  obtain ⟨H,_,_,ih,kh,g,og,hg,ker⟩ := normalize_sum_label idem killed (f := π ∘ f)
    (fun s z => (congrArg π (hom s z)).trans (hp s _)) a
  exact ⟨H,inferInstance,inferInstance,ih,kh,g,og,hg,fun x => (ker x).trans (eqn x)⟩

/-- Linear clause of 7.24.1. A nonempty box of linear subuniverses in a
compatible relation has a linear image at each binary-free output coordinate. -/
theorem linear_box_projection {I : Type} {A : I → Type} [Finite X] [Finite B] {w : Op X (m+2)}
    {v : ∀ i, Op (A i) (m+2)} (hv : ∀ i, Idempotent (v i)) {C : ∀ i, Set (A i)}
    (lin : ∀ i, LinearStrategyBlock (v i) (C i)) {f : ∀ i, X → A i}
    (hf : ∀ i, AlgHom (singleAlg w) (singleAlg (v i)) (f i)) {u : Op B (m+2)}
    (bf : BinaryFree (singleAlg u)) {g : X → B} (hg : AlgHom (singleAlg w) (singleAlg u) g)
    (og : Function.Surjective g) (ne : ∃ x, ∀ i, f i x ∈ C i) :
    LinearStrategyBlock u (g '' {x | ∀ i, f i x ∈ C i}) := by
  classical
  let P := (i : I) → (j : PrimeSumCoordinate (v i)) → ZMod j.prime
  let q (x : X) : P := fun i => primeCoordinates (v i) (f i x)
  have iq : Idempotent (sumOp (K := P) (m+2)) := by
    intro a; funext i
    simpa only [sumOp,P,Finset.sum_apply] using primeCoordinates_idem (hv i) (a i)
  have hq : AlgHom (singleAlg w) (singleAlg (sumOp (m+2))) q := by
    intro s x; funext i
    have e := (congrArg (primeCoordinates (v i)) (hf i s x)).trans (primeCoordinates_hom (v i) s _)
    simpa only [singleAlg,sumOp,q,P,Finset.sum_apply,Function.comp_def] using e
  let U : Set X := {x | ∀ i, f i x ∈ C i}
  have closed : IsSubuniverse (singleAlg w) U := by
    intro s x hx i; rw [hf i]; exact (lin i).1 s _ (fun j => hx j i)
  obtain ⟨H,_,_,ih,kh,tag,ot,ht,ker⟩ := saturated_label_presentation iq
    (fun z => funext (fun i => primeCoordinates_killed (hv i) (z i))) hq closed ne
    (fun x y e hx i => (lin i).2 _ _ ((primeCoordinates_kernel ..).mpr (congrFun e i)) (hx i))
  let R (b : B) (z : H) := ∃ x, g x = b ∧ tag x = z
  have cl : Compatible (singleAlg u) (singleAlg (sumOp (m+2))) R := by
    intro s x y h; choose z ex ey using h
    exact ⟨w z,(hg s z).trans (congrArg u (funext ex)),(ht s z).trans (congrArg (sumOp _) (funext ey))⟩
  have sd : Subdirect R := ⟨fun b => by obtain ⟨x,rfl⟩ := og b; exact ⟨_,x,rfl,rfl⟩,
    fun z => by obtain ⟨x,rfl⟩ := ot z; exact ⟨_,x,rfl,rfl⟩⟩
  constructor
  · intro s x h; choose z hz ez using h
    exact ⟨_,closed s z hz,(hg s z).trans (congrArg u (funext ez))⟩
  · rintro a b con ⟨x,hx,rfl⟩
    obtain ⟨y,ey,zy⟩ := linear_incidence_saturation ih (strategyExponent_squarefree m) kh cl sd
      (linear_fibers_rectangular ih bf cl sd.1) con (z := 0) ⟨x,rfl,(ker x).mpr hx⟩
    exact ⟨y,(ker y).mp zy,ey⟩

end ZhukCSP
