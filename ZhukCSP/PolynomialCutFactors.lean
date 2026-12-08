import ZhukCSP.RestrictionStage
import ZhukCSP.TwoPointCentralPins

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m}

/-- A surjective polynomially complete factor with free target in the
sense of the 2024 paper gives a root PC step at each of its values. -/
theorem polynomial_factor_pin [Nonempty X] (F : Factor X) [Nontrivial F.target]
    (pc : PolynomiallyComplete (algebra F.target)) (free : BACFree F.target) (q : F.target) :
    ∃ C : Subalg X, (∀ a, a ∈ C.elts ↔ F.map a=q) ∧ Step (.factor .pc) C (Subalg.full X) := by
  let B := Subalg.full X
  obtain ⟨a,ea⟩ := F.onto q
  let b : B.elts := ⟨a,trivial⟩
  let Y := B.image F.hom
  let g (x : F.target) : Y.alg := ⟨x,by obtain ⟨s,es⟩ := F.onto x; exact ⟨s,trivial,es⟩⟩
  have sur : Function.Surjective g := fun x => ⟨x.val,Subtype.ext rfl⟩
  have hg : F.target.Hom Y.alg g := fun _ _ => Subtype.ext rfl
  have all := pc_full_star pc
  obtain ⟨d,ne⟩ := exists_ne (F.map a)
  obtain ⟨y,ey⟩ := F.onto d
  exact ⟨F.fibre B b,fun x => ⟨fun h => h.2.trans ea,fun h => ⟨trivial,h.trans ea.symm⟩⟩,
    F.kernel,F.fibre_step B b ((full_star_pc_iff free all).mpr pc) (fun _ _ _ _ => all _ _)
      (free.image hg sur) ⟨y,trivial,fun e => ne (ey.symm.trans e)⟩⟩

end ZhukCSP.Simplified

namespace ZhukCSP.Algorithm
open Search Simplified

/-- Two ways to realize the prescribed value as a 2024 restriction.
The cardinality bound follows from surjectivity of the driver's factor. -/
def PCPointPins (k d : Nat) : Prop :=
  ∀ (Y : StrategyCarrier k) [Nontrivial Y], Fintype.card Y ≤ d →
    PolynomiallyComplete (algebra Y) → BinaryFree (algebra Y) → CenterFree Y.op →
    ∀ q : Y, BACFree Y ∨ Central (algebra Y) {q}

/-- Recover the precise factor, its two priority exclusions and its size
from the supplied cut on the current finite domain. -/
theorem driver_pc_free_factor {qs : Input n d} {D : State n d} {c : Move n d}
    {w : Fin n → Op (Fin d) (k+2)} (h : CutPremises qs D c w .pc) :
    ∃ F : Factor (domainAlg (cutStage h).special c.var), ∃ (_ : Nontrivial F.target) (b : F.target),
      PolynomiallyComplete (algebra F.target) ∧ BACFree F.target ∧
      Fintype.card F.target ≤ d ∧ ∀ a, a.val ∈ c.keep ↔ F.map a=b := by
  let X := domainAlg (cutStage h).special c.var
  let _ : Nonempty X := ⟨(cut_fibre_bounds h).1.choose⟩
  obtain ⟨cl,Y,fin,non,v,f,b,sur,hom,pc,keep⟩ := h.genuine
  let hw := special_wnu_subOp (h.special c.var) cl
  let T : StrategyCarrier k := ⟨Y,fin,v,special_wnu_image hw hom sur⟩
  let _ : Nontrivial T := non
  obtain ⟨bf,cf⟩ := h.pcPriority rfl c.var cl
  have lift (U : Set Y) (ne : U.Nonempty) : (f ⁻¹' U).Nonempty := by
    obtain ⟨y,hy⟩ := ne; obtain ⟨a,rfl⟩ := sur y; exact ⟨a,hy⟩
  have down (U : Set Y) (e : f ⁻¹' U = Set.univ) : U=Set.univ := by
    apply Set.eq_univ_iff_forall.mpr; intro y; obtain ⟨a,rfl⟩ := sur y; exact Set.eq_univ_iff_forall.mp e a
  have size : Fintype.card T ≤ d := (Fintype.card_le_of_surjective f sur).trans
    ((Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin d))
  let e := fibreRead (D := D) c.var
  let F : Factor X := ⟨T,f ∘ e,(fun s x => hom s (e ∘ x)),sur.comp e.surjective⟩
  exact ⟨F,non,b,pc,⟨(fun U ab ne => down U (bf _ (preimage_absorbs hom ab) (lift U ne))),
    (fun U cen ne => down U (cf _ (Simplified.central_preimage hom cen) (lift U ne)))⟩,
    size,fun a => Set.ext_iff.mp keep (e a)⟩

theorem driver_pc_factor {qs : Input n d} {D : State n d} {c : Move n d}
    {w : Fin n → Op (Fin d) (k+2)} (h : CutPremises qs D c w .pc) :
    ∃ F : Factor (domainAlg (cutStage h).special c.var), ∃ (_ : Nontrivial F.target) (b : F.target),
      PolynomiallyComplete (algebra F.target) ∧ BinaryFree (algebra F.target) ∧ CenterFree F.target.op ∧
      Fintype.card F.target ≤ d ∧ ∀ a, a.val ∈ c.keep ↔ F.map a=b := by
  obtain ⟨F,non,b,pc,free,size,keep⟩ := driver_pc_free_factor h
  exact ⟨F,non,b,pc,free.1,fun U rel => free.2 U (central_of_relational rel),size,keep⟩

theorem pc_cut_at_factor {qs : Input n d} {D : State n d} {c : Move n d}
    {w : Fin n → Op (Fin d) (k+2)} (h : CutPremises qs D c w .pc)
    (F : Factor (domainAlg (cutStage h).special c.var)) [Nontrivial F.target] (b : F.target)
    (pc : PolynomiallyComplete (algebra F.target)) (keep : ∀ a, a.val ∈ c.keep ↔ F.map a=b)
    (point : BACFree F.target ∨ Central (algebra F.target) {b}) : Sat qs D → Sat qs (side D c true) := by
  let X := domainAlg (cutStage h).special c.var
  rcases point with free | singleton
  · apply cut_side_of_step h
    intro _
    obtain ⟨C,eqn,st⟩ := polynomial_factor_pin F pc free b
    exact ⟨C,fun a ha => (keep a).mpr ((eqn a).mp ha),
      .factor .pc,Or.inr (Or.inr rfl),st⟩
  · apply local_cut_side h .central (Or.inr rfl)
    have eqn : {a : X | a.val ∈ c.keep} = F.map ⁻¹' {b} := Set.ext keep
    exact eqn.symm ▸ Simplified.central_preimage F.hom singleton

theorem pc_cut_of_point_pins {qs : Input n d} {D : State n d} {c : Move n d}
    {w : Fin n → Op (Fin d) (k+2)} (pins : PCPointPins k d) (h : CutPremises qs D c w .pc) :
    Sat qs D → Sat qs (side D c true) := by
  obtain ⟨F,non,b,pc,bf,cf,size,keep⟩ := driver_pc_factor h
  exact pc_cut_at_factor h F b pc keep (pins F.target size pc bf cf b)

/-- Every PC fibre selected after excluding geometric centers is a root step of Theorem 43. -/
theorem pc_cut_side {qs : Input n d} {D : State n d} {c : Move n d}
    {w : Fin n → Op (Fin d) (k+2)} (h : CutPremises qs D c w .pc) :
    Sat qs D → Sat qs (side D c true) := by
  obtain ⟨F,_,b,pc,free,_,keep⟩ := driver_pc_free_factor h
  exact pc_cut_at_factor h F b pc keep (Or.inl free)

theorem geometric_restriction_laws {w : Fin n → Op (Fin d) m} (qs : Input n d) :
    RestrictionLaws qs w := by
  match m with
  | 0 | 1 =>
    have no {D c t} (h : CutPremises qs D c w t) : False := by have := (h.special c.var).1.1; omega
    exact ⟨fun _ _ h => (no h).elim, fun _ _ h => (no h).elim, fun _ _ h => (no h).elim⟩
  | _+2 => exact ⟨fun _ _ => binary_cut_side, fun _ _ => central_cut_side, fun _ _ => pc_cut_side⟩

theorem restriction_laws_of_point_pins {w : Fin n → Op (Fin d) m}
    (pins : ∀ k, m=k+2 → PCPointPins k d) (qs : Input n d) : RestrictionLaws qs w := by
  cases m with
  | zero =>
    have no {D c t} (h : CutPremises qs D c w t) : False := by have := (h.special c.var).1.1; omega
    exact ⟨fun _ _ h => (no h).elim,fun _ _ h => (no h).elim,fun _ _ h => (no h).elim⟩
  | succ m =>
    cases m with
    | zero =>
      have no {D c t} (h : CutPremises qs D c w t) : False := by have := (h.special c.var).1.1; omega
      exact ⟨fun _ _ h => (no h).elim,fun _ _ h => (no h).elim,fun _ _ h => (no h).elim⟩
    | succ k => exact ⟨fun _ _ => binary_cut_side,fun _ _ => central_cut_side,fun _ _ => pc_cut_of_point_pins (pins k rfl)⟩

/-- Every priority-aware cut on at most two values satisfies the staged
driver's exact restriction contract, including polynomially complete cuts. -/
theorem restriction_laws_two_values {w : Fin n → Op (Fin d) m} (small : d ≤ 2)
    (qs : Input n d) : RestrictionLaws qs w :=
  restriction_laws_of_point_pins (fun _ _ Y _ size _ free _ q =>
    two_point_central_pin (size.trans small) (X := Y) free q) qs

end ZhukCSP.Algorithm
