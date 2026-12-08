import ZhukCSP.PolyLinearQuotients
import ZhukCSP.Dispatch

namespace ZhukCSP.PolyLinear

theorem maximal_kernel {w : Op A (m+2)} (hw : Idempotent w) (f : Coordinate w)
    (θ : Congruence (singleAlg w)) (le : ∀ a b, f.read a = f.read b → θ.r a b) :
    (∀ a b, θ.r a b → f.read a = f.read b) ∨ ∀ a b, θ.r a b := by
  classical
  let _ : Fact f.p.Prime := ⟨f.prime⟩
  let R (u v : ZMod f.p) := ∃ a b, θ.r a b ∧ f.read a = u ∧ f.read b = v
  have diag u : R u u := by obtain ⟨a,rfl⟩ := f.onto u; exact ⟨a,a,θ.refl _,rfl,rfl⟩
  rcases prime_graph_or_full f.p R (fun u => ⟨u,diag u⟩) (by
    rintro _ _ _ _ _ _ ⟨a,b,h,rfl,rfl⟩ ⟨c,d,k,rfl,rfl⟩ ⟨e,g,l,rfl,rfl⟩
    let x : Tuple A (m+2) := Fin.cons a (Fin.cons e (fun _ : Fin m => c))
    let y : Tuple A (m+2) := Fin.cons b (Fin.cons g (fun _ : Fin m => d))
    refine ⟨w x,w y,θ.compat () x y ?_,f.heap hw a c e,f.heap hw b d g⟩
    exact Fin.forall_fin_succ.mpr ⟨h,Fin.forall_fin_succ.mpr ⟨l,fun _ => k⟩⟩) with full | ⟨F,t,gr⟩
  · right; intro a b
    obtain ⟨u,v,h,e,k⟩ := full (f.read a) (f.read b)
    exact θ.trans (le _ _ e.symm) (θ.trans h (le _ _ k))
  · left; intro a b h
    exact ((gr _ _).mp (diag _)).trans ((gr _ _).mp ⟨a,b,h,rfl,rfl⟩).symm

/-- An algebra isomorphism from the actual quotient to the chosen product. -/
theorem product_quotient [Fintype A] [Nonempty A] {w : Op A (m+2)} (hw : Idempotent w) :
    ∃ (C : Chart w) (e : Quotient (intersection w).toSetoid ≃ ((i : C.I) → ZMod (C.p i))),
      (∀ a, e (Quotient.mk _ a) = C.read a) ∧
      ∀ x i, e ((intersection w).quotAlg.op () x) i = ∑ j, e (x j) i := by
  obtain ⟨C,h⟩ := least_chart hw
  let q := Quotient.lift C.read (fun _ _ e => (h _ _).mpr e)
  have inj : Function.Injective q := by
    intro a b
    induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        exact fun eqn => Quotient.sound ((h a b).mp eqn)
  have onto : Function.Surjective q := fun z => by
    obtain ⟨a,rfl⟩ := C.onto z; exact ⟨Quotient.mk _ a,rfl⟩
  refine ⟨C,Equiv.ofBijective q ⟨inj,onto⟩,fun _ => rfl,fun x i => ?_⟩
  change C.read (w (fun j => (x j).out)) i = ∑ j, q (x j) i
  rw [C.law]
  exact Finset.sum_congr rfl (fun j _ => congrFun (congrArg q (Quotient.out_eq (x j))) i)

theorem least_among_products {w : Op A m} (θ : Congruence (singleAlg w))
    (C : Chart (θ.quotAlg.op ())) (sep : Function.Injective C.read)
    {a b} (h : (intersection w).r a b) : θ.r a b := by
  apply Quotient.exact
  apply sep
  funext i
  let f := C.coord i
  exact h ⟨f.p,f.prime,fun x => f.read (Quotient.mk _ x),f.onto.comp Quotient.mk_surjective,
    fun x => (congrArg f.read (quotient_hom θ () x)).trans (f.law _)⟩

theorem proper_in_linear_case [Fintype A] [Nontrivial A] {w : Op A m} (hw : SpecialWNU w)
    (free : ∀ k U, k ≠ CutKind.affine → k.realizes w U → U.Nonempty → U = Set.univ) :
    ∃ a b, ¬ (intersection w).r a b := by
  obtain ⟨k,U,h,ne,proper⟩ := fourTypes_cut hw
  have isAffine : k = .affine := by by_contra e; exact proper (free k U e h ne)
  subst k
  obtain ⟨p,hp,f,_,onto,law,_⟩ := h
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := onto 0
  obtain ⟨b,hb⟩ := onto 1
  exact ⟨a,b,fun eqn => zero_ne_one (ha.symm.trans ((eqn ⟨p,hp,f,onto,law ()⟩).trans hb))⟩

end ZhukCSP.PolyLinear
