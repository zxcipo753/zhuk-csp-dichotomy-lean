import ZhukCSP.PolyInputDecisionTree

namespace ZhukCSP.PolyInputLowerBound

open Search Algorithm PolyLaws

/-- No nonempty proper domain restriction exists on the one-element
template in the input lower bound. -/
theorem singleton_nonlinear (w : Op (Fin 1) m) : NonlinearSafeRestriction w := by
  constructor; intro n qs
  have impossible (D : State n 1) (c : Move n 1) (k) (prem : CutPremises qs D c (fun _ => w) k) : False := by
    obtain ⟨⟨a,ha⟩,strict⟩ := prem.proper
    apply strict.not_ge
    intro b _
    exact (Subsingleton.elim a b) ▸ ha
  exact ⟨fun D c h _ => (impossible D c _ h).elim,fun D c h _ => (impossible D c _ h).elim,
    fun D c h _ => (impossible D c _ h).elim⟩

/-- A prime-field coordinate cannot occur on a singleton domain. All
parameter points therefore have the same solution fibre. -/
theorem singleton_linear (w : Op (Fin 1) m) : LinearWeakeningLaw w := by
  constructor; intro n D P qs _
  have empty (v : Fin n) (j : (P.chart v).I) : False := by
    have dom : Fintype.card (DomainAt D v) ≤ 1 := by
      simpa using Fintype.card_le_of_injective (fun a : DomainAt D v => a.val) Subtype.val_injective
    have nonzero := Fintype.card_pos_iff.mpr (Nonempty.intro j)
    have power := (P.chart v).card_bound
    have large := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ Fintype.card (P.chart v).I by omega)
    omega
  by_cases existsLift : ∃ x, P.Lifts qs x
  · obtain ⟨x,y,rows,_⟩ := existsLift
    exact Or.inr (Or.inl (fun _ => ⟨y,rows,fun v => funext (fun j => (empty v j).elim)⟩))
  · exact Or.inl fun x h => existsLift ⟨x,h⟩

/-- The two restriction laws hold for the counterexample, and its decisions
coincide with those of the audited top-level entry point. -/
theorem solver_reader_exceeds (c e : Nat) :
    ∃ C : PolyPreprocess.Catalog 1, ∃ valid : C.Valid template,
      NonlinearSafeRestriction C.apply ∧ LinearWeakeningLaw C.apply ∧
      ∃ L : Nat, ∀ r : Reader L,
        (∀ x, r.eval x = PolySolve.decide template (fun (b : Bool) _ => inferInstanceAs (Decidable (b = true))) C valid (callback x) [()]) →
        c*3^e < (r.path (fun _ => false)).length := by
  obtain ⟨w,poly,wnu⟩ := callback_wnu
  obtain ⟨C,valid⟩ := PolyPreprocess.catalog_for_wnu template poly wnu
  obtain ⟨L,all⟩ := every_reader_exceeds c e
  refine ⟨C,valid,singleton_nonlinear _,singleton_linear _,L,fun r same => all r (fun x => ?_)⟩
  rw [same]
  apply PolySolve.decide_iff
  intro j; exact List.mem_singleton.mpr (Subsingleton.elim (α := Unit) j ())

/-- Increasing the number of private callback bits leaves the solver's
returned pair on all-zero inputs unchanged, even though its reader must
inspect arbitrarily many bits. -/
theorem identical_ledger (C : PolyPreprocess.Catalog 1) (valid : C.Valid template) (L : Nat) :
    let rel := fun (b : Bool) (_ : Tuple (Fin 1) 1) => inferInstanceAs (Decidable (b = true))
    PolySolve.run template rel C valid (callback (fun _ : Fin L => false)) [()] =
      PolySolve.run template rel C valid (callback (fun _ : Fin 0 => false)) [()] := by
  intro rel
  have zero (j : Nat) : evenBits (fun _ : Fin j => false) = true := by simp [evenBits,scan_spec]
  simp only [PolySolve.run,PolyMeter.readInput,callback]
  rw [zero L,zero 0]

end ZhukCSP.PolyInputLowerBound
