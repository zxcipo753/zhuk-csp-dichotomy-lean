import ZhukCSP.PolyLinearDriver
import ZhukCSP.PolyTemplateCatalog

namespace ZhukCSP.PolySolve

open Search PolyPreprocess PolyLaws PolyLaws.Parameters
variable {w : Op (Fin d) (m+2)} {D : State n d}

theorem picked_affine {tab : TableOf d} (absent : pick D tab = none) (v : Fin n)
    {c} (entry : tab (fibre D v) = some c) : c.kind = .affine := by
  let a : Candidate n d := ⟨v,c⟩
  have mem : a ∈ preferred D tab := preferred_mem.mpr ((listed D tab a).mpr entry)
  simp [pick] at absent
  have bound : 1 < priority c.kind := absent.1 a mem
  have pc : c.kind ≠ .pc := absent.2 a mem
  cases e : c.kind <;> simp_all [priority]

theorem linear_free {tab : TableOf d} (good : ValidTable w tab) (hw : SpecialWNU w)
    (absent : pick D tab = none) (dom : DomainsClosed (fun _ => w) D) (v) :
    BinaryFree (singleAlg (domainOp dom v)) ∧ CenterFree (domainOp dom v) := by
  let cl := fibre_closed dom v
  let f := (asFibre (D := D) v).symm
  have hom : AlgHom (singleAlg (subOp cl)) (singleAlg (domainOp dom v)) f := fun _ _ => rfl
  have exclude (k : CutKind) (low : priority k < 3) (U : Set (DomainAt D v))
      (real : k.realizes (subOp cl) (f ⁻¹' U)) (ne : U.Nonempty) : U = Set.univ := by
    by_contra proper
    have notFull : f ⁻¹' U ≠ Set.univ := fun full => proper (Set.eq_univ_iff_forall.mpr (fun a => by
      obtain ⟨a,rfl⟩ := f.surjective a; exact Set.eq_univ_iff_forall.mp full a))
    obtain ⟨b,hb,kind⟩ := block_entry cl real (ne.preimage f.surjective) notFull
    have positive := Finset.card_pos.mpr hb.2.1
    have less := Finset.card_lt_card hb.2.2
    obtain ⟨c,hc⟩ := good.2 _ cl (by omega)
    have cmp := (good.1 _ _ hc).2 b hb
    rw [picked_affine absent v hc,kind] at cmp
    exact (Nat.not_lt_of_ge cmp) low
  exact ⟨fun U h ne => exclude .binary (by decide) U (preimage_absorbs hom h) ne,
    fun U h ne => exclude .central (by decide) U
      (Simplified.central_of_relational (central_preimage (special_wnu_subOp hw cl) hom f.surjective h)) ne⟩

theorem quotient_cap (P : Parameters w D) {tab : TableOf d} (good : ValidTable w tab)
    (absent : pick D tab = none) (big : 1 < k) (cap : Cap k D) (x) (v) : (fibre (P.pin x) v).card < k := by
  by_cases small : (fibre D v).card ≤ 1
  · have sub : P.pin x ⊆ D := Finset.filter_subset ..
    have incl : fibre (P.pin x) v ⊆ fibre D v := fun a h =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub (Finset.mem_filter.mp h).2⟩
    exact (Finset.card_le_card incl).trans_lt (small.trans_lt big)
  · obtain ⟨c,hc⟩ := good.2 _ (fibre_closed P.closed v) (Nat.lt_of_not_ge small)
    obtain ⟨⟨⟨cl,real⟩,_,_⟩,_⟩ := good.1 _ _ hc
    rw [picked_affine absent v hc] at real
    obtain ⟨p,prime,f,_,onto,hom,_⟩ := real
    let _ : Fact p.Prime := ⟨prime⟩
    let g : PolyLinear.Coordinate (domainOp P.closed v) :=
      ⟨p,prime,f ∘ asFibre v,onto.comp (asFibre v).surjective,fun t => hom () ((asFibre v) ∘ t)⟩
    obtain ⟨a,ha⟩ := g.onto 0; obtain ⟨b,hb⟩ := g.onto 1
    exact (P.pin_smaller x v ⟨a,b,fun eqn => zero_ne_one (ha.symm.trans ((eqn g).trans hb))⟩).trans_le (cap v)

theorem quotient_closed (P : Parameters w D) (idem : Idempotent w) (x) :
    DomainsClosed (fun _ => w) (P.pin x) := by
  intro v a ha
  let y j := (P.mem_pin x v (a j)).mp (ha j)
  let z (j : Fin (m+2)) : DomainAt D v := ⟨a j,(y j).choose⟩
  have eqn (j) : (P.chart v).read (z j) = P.eval x v := (y j).choose_spec
  apply (P.mem_pin x v _).mpr
  refine ⟨P.closed v a (fun j => (y j).choose),?_⟩; funext i
  let f := (P.chart v).coord i
  have same := (P.chart v).law z i
  change f.read (domainOp P.closed v z) = _
  rw [show f.read (domainOp P.closed v z) = ∑ j, (P.chart v).read (z j) i from same]
  simp only [eqn]
  obtain ⟨b,hb⟩ := f.onto (P.eval x v i)
  rw [← hb]
  exact (f.law (fun _ => b)).symm.trans (congrArg f.read (Subtype.ext (idem b.val)))

end ZhukCSP.PolySolve
