import ZhukCSP.LinearQuotientCoordinates
import ZhukCSP.LocalDividingParents
import ZhukCSP.LocalStrongTraces

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} {B C P : Subalg X}

theorem no_local_step_of_free {T} (free : BACFree B.alg) (st : Step (.localStep T) C B) : False := by
  obtain ⟨_,ss,_,typed⟩ := st
  let U : Set B.alg := Subtype.val ⁻¹' C.elts
  obtain ⟨a,ha⟩ := C.live
  have ne : U.Nonempty := ⟨⟨a,ss.subset ha⟩,ha⟩
  have all : U = Set.univ := by
    cases T with
    | ba => exact free.1 _ typed ne
    | central => exact free.2 _ typed ne
    | strong =>
      obtain ⟨G,sub,hg,ba,_⟩ := typed
      exact Set.eq_univ_iff_forall.mpr (fun x => sub (Set.eq_univ_iff_forall.mp (free.1 G ba hg) x))
  obtain ⟨_,b,hb,out⟩ := Set.ssubset_iff_exists.mp ss
  exact out (Set.eq_univ_iff_forall.mp all (⟨b,hb⟩ : B.alg))

theorem local_chain_eq_of_free (hist : AbsorptionChain C B) (free : BACFree B.alg) : C = B := by
  induction hist with
  | refl => rfl
  | cons _ edge _ ih =>
    obtain rfl := ih free
    exact (no_local_step_of_free free edge).elim

/-- Trace one history onto an independently chosen parent. No ancestry
between the chosen parent and the endpoint of the history is needed. -/
theorem intersection_local_history [Nonempty X] (B : Subalg X) (hist : AbsorptionChain C (Subalg.full X))
    (live : (B.elts ∩ C.elts).Nonempty) :
    ∃ U : Subalg X, U.elts = B.elts ∩ C.elts ∧ AbsorptionChain U B := by
  have idh : X.Hom X id := fun _ _ => rfl
  have pair : ∃ x ∈ B.elts, id x ∈ C.elts := by obtain ⟨a,hb,hc⟩ := live; exact ⟨a,hb,hc⟩
  obtain ⟨par,chain⟩ := absorption_trace B idh hist pair
  have eqn : B.trace (Subalg.full X) idh par = B := Subalg.ext (Set.ext (fun _ => ⟨And.left,fun h => ⟨h,trivial⟩⟩))
  exact ⟨_,rfl,eqn ▸ chain⟩

/-- Clause 78(d) for any dividing congruence of B when the other
history has BA and central steps. Every parent class is represented. -/
theorem dividing_meets_local_history [Nonempty X] {T σ} {D : Subalg X} (st : StepAt (.factor T) σ D B)
    (hist : AbsorptionChain C (Subalg.full X)) (live : (B.elts ∩ C.elts).Nonempty) :
    ∀ a ∈ B.elts, ∃ b ∈ B.elts ∩ C.elts, σ.r b a := by
  obtain ⟨U,eqn,chain⟩ := intersection_local_history B hist live
  obtain ⟨_,F,ker,_,_,free,_⟩ := st
  have img := congrArg Subalg.elts (local_chain_eq_of_free (chain.map F.hom) free)
  intro a ha
  obtain ⟨b,hb,e⟩ := (Set.ext_iff.mp img (F.map a)).mpr ⟨a,ha,rfl⟩
  exact ⟨b,eqn ▸ hb,(ker _ _).mpr e⟩

/-- Clause 78(s) for the same independent histories. -/
theorem simultaneous_meets_local_history [Nonempty X] {G : Set X} (both : BothIn G B)
    (occupied : ∃ a ∈ B.elts, a ∈ G) (hist : AbsorptionChain C (Subalg.full X))
    (live : (B.elts ∩ C.elts).Nonempty) : ∃ a ∈ B.elts ∩ C.elts, a ∈ G := by
  obtain ⟨U,eqn,chain⟩ := intersection_local_history B hist live
  obtain ⟨a,ha,hg⟩ := strong_meets_both chain.strong both occupied
  exact ⟨a,eqn ▸ ha,hg⟩

/-- Cardinality alternative in 78(d) for a full-star linear congruence
and arbitrary closed parents, including unrelated mixed histories. -/
theorem full_linear_intersection_classes {σ : Congruence (algebra X)} (lin : FullStarLinear σ)
    (B C : Subalg X) : (∀ a ∈ B.elts ∩ C.elts, ∀ b ∈ B.elts ∩ C.elts, σ.r a b) ∨
      ∀ a ∈ B.elts, ∃ b ∈ B.elts ∩ C.elts, σ.r b a := by
  classical
  by_cases one : ∀ a ∈ B.elts ∩ C.elts, ∀ b ∈ B.elts ∩ C.elts, σ.r a b
  · exact Or.inl one
  push Not at one
  obtain ⟨a,ha,b,hb,out⟩ := one
  obtain ⟨c,det⟩ := full_linear_coordinate lin
  let z := basedCoordinate c a
  let _ : Fact z.prime.Prime := ⟨z.primality⟩
  let U := z.label '' (B.elts ∩ C.elts)
  have cl : IsSubuniverse (singleAlg (sumOp (K := ZMod z.prime) (m+2))) U :=
    image_closed z.hom (fun s t h => ⟨B.closed s t (fun i => (h i).1),C.closed s t (fun i => (h i).2)⟩)
  have zero : (0 : ZMod z.prime) ∈ U := ⟨a,ha,sub_self _⟩
  have apart : z.label b ≠ 0 := fun e => out ((det a b).mpr (sub_eq_zero.mp e).symm)
  have all := prime_sum_subuniverse_full z.prime m (special_wnu_image X.special z.hom z.onto).1.2.1
    cl zero (Set.mem_image_of_mem z.label hb) apart
  right; intro v _
  obtain ⟨u,hu,e⟩ := Set.eq_univ_iff_forall.mp all (z.label v)
  exact ⟨u,hu,(det u v).mpr (sub_left_inj.mp e)⟩

end ZhukCSP.Simplified
