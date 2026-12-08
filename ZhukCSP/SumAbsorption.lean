import ZhukCSP.PCLinearSeparation

namespace ZhukCSP

/-- Term operations of a sum algebra are additive on the entire input tuple. -/
theorem sum_term_add [AddCommGroup G] (t : Term (oneOpSig m) X) (x y : X → G) :
    t.eval (singleAlg (sumOp m)) (x + y) =
      t.eval (singleAlg (sumOp m)) x + t.eval (singleAlg (sumOp m)) y := by
  induction t with
  | var => rfl
  | app s args ih =>
    change (∑ i, (args i).eval _ (x+y)) = (∑ i, (args i).eval _ x) + ∑ i, (args i).eval _ y
    simp only [ih,Finset.sum_add_distrib]

/-- Absorption permits each individual summand of a translation. Idempotence
says that all these translations together give precisely the chosen difference. -/
theorem sum_absorber_full [AddCommGroup G] {m : Nat} (hi : Idempotent (sumOp (K := G) m))
    {U : Set G} (abs : Absorbing (singleAlg (sumOp m)) U Set.univ) (ne : U.Nonempty) : U = Set.univ := by
  classical
  obtain ⟨n,_,_,_,_,t,ht⟩ := abs
  have idem (a : G) := term_idem (M := singleAlg (sumOp m)) (fun _ => hi) t a
  let L : (Fin n → G) →+ G := {
    toFun := fun x => t.eval (singleAlg (sumOp m)) x
    map_zero' := idem 0
    map_add' := sum_term_add t }
  obtain ⟨a,ha⟩ := ne
  apply Set.eq_univ_iff_forall.mpr
  intro b
  let δ (i : Fin n) (j : Fin n) := if j = i then b-a else 0
  have step (c : G) (hc : c ∈ U) (i : Fin n) : c + L (δ i) ∈ U := by
    have h := ht ((fun _ => c) + δ i) i (fun _ => trivial)
      (fun j hj => by simpa [δ,hj] using hc)
    change L ((fun _ => c) + δ i) ∈ U at h
    rwa [map_add,show L (fun _ => c) = c from idem c] at h
  have add (F : Finset (Fin n)) : a + ∑ i ∈ F, L (δ i) ∈ U := by
    induction F using Finset.induction_on with
    | empty => simpa using ha
    | insert i F fresh ih => simpa [Finset.sum_insert fresh,add_left_comm,add_assoc,add_comm] using step _ ih i
  have all : ∑ i, δ i = fun _ => b-a := by
    funext j; simp [Finset.sum_apply,δ]
  have h := add Finset.univ
  rwa [← map_sum,all,show L (fun _ => b-a) = b-a from idem _,add_sub_cancel] at h

theorem sum_centerFree [Fintype G] [AddCommGroup G] {m : Nat} (hi : Idempotent (sumOp (K := G) m)) :
    CenterFree (sumOp (K := G) m) :=
  fun _ h ne => sum_absorber_full hi (central_absorbing h) ne

theorem sum_binaryFree [AddCommGroup G] {m : Nat} (hi : Idempotent (sumOp (K := G) m)) :
    BinaryFree (singleAlg (sumOp (K := G) m)) :=
  fun _ h ne => sum_absorber_full hi ⟨2,h⟩ ne

/-- Every PC quotient of an idempotent sum has just one element. -/
theorem sum_pc_block_full [Finite G] [AddCommGroup G]
    (hi : Idempotent (sumOp (K := G) (m+2))) {U : Set G}
    (pc : PCSubuniverse (sumOp (m+2)) U) : U = Set.univ := by
  obtain ⟨n,θ,a,good,mem⟩ := pc
  apply Set.eq_univ_iff_forall.mpr; intro x
  apply (mem x).mpr; intro i
  let f := Quotient.mk (θ i).toSetoid
  have h := pc_image_of_sum_subsingleton (v := (θ i).quotAlg.op ()) hi f Quotient.mk_surjective
    (quotient_hom _) (good i).1
  exact Quotient.exact (h.elim (f x) (f (a i)))

end ZhukCSP
