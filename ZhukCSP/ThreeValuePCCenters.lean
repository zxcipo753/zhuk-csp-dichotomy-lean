import ZhukCSP.ThreeValuePCFactor
import ZhukCSP.PolynomialCutFactors
import ZhukCSP.SumAbsorption
import ZhukCSP.PolyCatalogCuts

namespace ZhukCSP.Simplified.ThreeValueFactor

def side (i : Fin 7) : Fin 2 := if i.val<3 then 0 else 1

def rowTag (b c : A) (j : Fin 2) (i : Fin 7) : A :=
  let n := if j=0 then 3 else 0
  if i.val=n ∨ i.val=n+1 ∧ (b=2 ∨ c=2) then b else c

theorem tag_property : ∀ (b c : A) (j : Fin 2), w (rowTag b c j)=b ∧
    ∀ i, rowTag b c j i=c ∨ rowTag b c j i=b ∧ side i≠j := by decide

/-- Any universal row forces every row to be universal, using the same
binary absorption term with an independently chosen tag tuple on each side. -/
theorem relational_free : CenterFree w := by
  intro U cen ⟨c,hc⟩
  obtain ⟨_,B,_,_,u,R,_,sd,comp,free,rows⟩ := cen
  apply Set.eq_univ_iff_forall.mpr; intro b
  let K : Set B := {v | R b v}
  have full := (rows c).mp hc
  have cl : IsSubuniverse (singleAlg u) K := fun s x h =>
    (congrArg (fun z => R z (u x)) (special.1.2.1 b)).mp (comp s (fun _ => b) x h)
  let t : Term (oneOpSig 7) (Fin 2) := .app () (fun i => .var (side i))
  have ab : BinaryAbsorbs (singleAlg u) K := by
    refine ⟨by decide,Set.subset_univ _,cl,fun _ _ _ => trivial,t,?_⟩
    intro x j _ near
    change R b (u (x ∘ side))
    rw [← (tag_property b c j).1]
    apply comp () (rowTag b c j) (x ∘ side)
    intro i
    rcases (tag_property b c j).2 i with e | ⟨e,ne⟩
    · rw [e]; exact full _
    · rw [e]; exact near _ ne
  exact (rows b).mpr (Set.eq_univ_iff_forall.mp (free K ab (sd.1 b)))

theorem two_central : Central (singleAlg w) {2} := by
  have near : ∀ (j : Fin 7) (a : A), w (spike j 2 a)=2 := by decide
  refine ⟨⟨7,by decide,Set.subset_univ _,fun _ x h =>
    (congrArg w (funext h)).trans (special.1.2.1 _),fun _ _ _ => trivial,.app () Term.var,?_⟩,?_⟩
  · intro x j _ h
    have eqn : x=spike j 2 (x j) := by
      funext i; by_cases e : i=j
      · simp [spike,e]
      · simpa [spike,e] using h i e
    exact (congrArg w eqn).trans (near j _)
  · intro b out bad
    have e : exchange 2 b b b := by
      apply generated_le (M := (singleAlg w).prod (singleAlg w))
        (U := {p : A × A | exchange 2 b p.1 p.2}) (fun s x h => exchange_closed _ _ s _ _ h) _ bad
      rintro ⟨x,y⟩ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact Or.inr ⟨rfl,rfl⟩
      · exact Or.inl ⟨rfl,rfl⟩
    exact e.elim (fun h => out h.1) (fun h => out h.2)

set_option maxRecDepth 3500 in
theorem zero_not_central : ¬ Central (singleAlg w) {0} := by
  let f (x : ZMod 2) : A := if x=0 then 0 else 1
  have hom : AlgHom (singleAlg (sumOp (K := ZMod 2) 7)) (singleAlg w) f := by
    rintro ⟨⟩; exact (by decide : ∀ x, f (sumOp 7 x) = w (f ∘ x))
  have idem : Idempotent (sumOp (K := ZMod 2) 7) := by unfold Idempotent; decide
  intro h
  obtain ⟨k,ab⟩ := h.absorbs
  have all := sum_absorber_full idem ⟨k,preimage_absorbs hom ab⟩ (show (f ⁻¹' ({0} : Set A)).Nonempty from ⟨0,rfl⟩)
  exact (by decide : f 1 ≠ 0) (Set.eq_univ_iff_forall.mp all 1)

abbrev carrier : StrategyCarrier 5 := ⟨A,inferInstance,w,special⟩

/-- An identity quotient on three values exhibits the mixed-center case
admitted by the former relational priority. -/
theorem zero_pin : PolynomiallyComplete (algebra carrier) ∧ BinaryFree (algebra carrier) ∧
    CenterFree carrier.op ∧ ¬ BACFree carrier ∧ ¬ Central (algebra carrier) {0} := by
  refine ⟨polynomially_complete,binary_free,relational_free,fun h => ?_,zero_not_central⟩
  exact (by decide : (0 : A) ≠ 2) (Set.eq_univ_iff_forall.mp (h.2 {2} two_central ⟨2,rfl⟩) 0)

theorem identity_pc_cut : CutKind.pc.realizes w {0} :=
  ⟨A,inferInstance,inferInstance,w,id,0,Function.surjective_id,fun _ _ => rfl,polynomially_complete,rfl⟩

theorem no_root_pc (U : Subalg carrier) : ¬ Step (.factor .pc) U (Subalg.full carrier) := by
  intro step
  obtain ⟨F,non,free,_,_⟩ := root_pc_factor step
  rcases pc_congruence_simple polynomially_complete F.kernel with inj | total
  · have im := central_image F.hom F.onto (fun _ => special.1.2.1) two_central
    have all := free.2 _ im ((Set.singleton_nonempty (2 : A)).image F.map)
    obtain ⟨a,ha,e⟩ := Set.eq_univ_iff_forall.mp all (F.map 0)
    exact (by decide : (2 : A) ≠ 0) ((show a=2 from ha) ▸ inj a 0 e)
  · obtain ⟨a,b,ne⟩ := @exists_pair_ne _ non
    obtain ⟨x,rfl⟩ := F.onto a; obtain ⟨y,rfl⟩ := F.onto b
    exact ne (total x y)

/-- A direct use of 43 at this root cannot impose the prescribed old
PC cut, even if it may choose a smaller nonempty block and any of the
three types permitted by that theorem. -/
theorem zero_no_root (U : Subalg carrier) (keep : U.elts ⊆ {0}) {t : StrongType}
    (kind : t=.localStep .ba ∨ t=.localStep .central ∨ t=.factor .pc) :
    ¬ Step t U (Subalg.full carrier) := by
  let B := Subalg.full carrier
  let f : B.alg → carrier := Subtype.val
  have hom : B.alg.Hom carrier f := fun _ _ => rfl
  have onto : Function.Surjective f := fun a => ⟨⟨a,trivial⟩,rfl⟩
  obtain ⟨a,ha⟩ := U.live
  have zero : (0 : A) ∈ U.elts := (show a=0 from keep ha) ▸ ha
  have mem : f '' (f ⁻¹' U.elts) = {0} := Set.ext fun x =>
    ⟨fun ⟨y,hy,e⟩ => e ▸ keep hy,fun (e : x=0) => ⟨⟨x,trivial⟩,e ▸ zero,rfl⟩⟩
  rcases kind with rfl | rfl | rfl
  · rintro ⟨_,_,_,ab⟩
    have mapped := image_absorbs hom onto ab
    rw [mem] at mapped
    have all := binary_free _ mapped ⟨0,rfl⟩
    exact (by decide : (1 : A) ≠ 0) (Set.eq_univ_iff_forall.mp all 1)
  · rintro ⟨_,_,_,cen⟩
    have mapped := central_image hom onto (fun _ => B.alg.special.1.2.1) cen
    exact zero_not_central (mem ▸ mapped)
  · exact no_root_pc U

/-- Every valid solver catalog actually chooses a geometric center at this root. -/
theorem catalog_selects_center {tab : Finset A → Option (DomainCut A)}
    (valid : PolyPreprocess.ValidTable w tab) :
    ∃ c, tab Finset.univ = some c ∧ c.kind = .central := by
  let D : Finset A := Finset.univ
  have cl : IsSubuniverse (singleAlg w) (D : Set A) := fun _ _ _ => Finset.mem_univ _
  let val : ↥D → A := Subtype.val
  let inc (a : A) : ↥D := ⟨a, Finset.mem_univ _⟩
  let U : Set ↥D := val ⁻¹' {2}
  have geometric : Central (singleAlg (subOp cl)) U :=
    central_preimage (show AlgHom (singleAlg (subOp cl)) (singleAlg w) val from fun _ _ => rfl) two_central
  have proper : U ≠ Set.univ := fun eqn => (by decide : (0 : A) ≠ 2)
    (Set.eq_univ_iff_forall.mp eqn (inc 0))
  obtain ⟨b, eligible, kind⟩ := PolyPreprocess.block_entry (k := .central) cl geometric
    ⟨inc 2, rfl⟩ proper
  obtain ⟨c, entry⟩ := valid.2 D cl (by decide)
  obtain ⟨⟨⟨closed, real⟩, live, strict⟩, least⟩ := valid.1 D c entry
  have priority := least b eligible
  rw [kind] at priority
  have noBinary : c.kind ≠ .binary := by
    intro eqn
    rw [eqn] at real
    have ab : BinaryAbsorbs (singleAlg w) (c.keep : Set A) :=
      preimage_absorbs (show AlgHom (singleAlg w) (singleAlg (subOp closed)) inc from
        fun _ _ => Subtype.ext rfl) real
    have full := binary_free _ ab (Finset.coe_nonempty.mpr live)
    exact strict.ne (Finset.coe_injective (full.trans Finset.coe_univ.symm))
  exact ⟨c, entry, by cases eqn : c.kind <;> simp_all [PolyPreprocess.priority]⟩

end ZhukCSP.Simplified.ThreeValueFactor
