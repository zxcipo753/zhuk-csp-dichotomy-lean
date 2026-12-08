import ZhukCSP.RetainedCopies
import ZhukCSP.T2Obstructions

namespace ZhukCSP

variable [Fintype V] [Fintype A] [DecidableEq V] {net : J → Table V A} {D E : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} (H : RectangularIncidences net D w)

/-- The common-variable conclusion of 9.12 after an unsatisfiable T1/T2
step. Repair the distinguished row while keeping the split value fixed.
A surviving constraint must detect a change at another variable. -/
theorem t2_shared_variable (u : V) (θ φ : Congruence (singleAlg (w u)))
    (one : OneConsistent net D) (cr : CrucialIn net D E w) (occ : Occurs net u)
    {child : L → Table (CopyVar ({u} : Set V)) A}
    (G : ExpandedCover (T2Network H u θ φ) (copyDomains {u} D) child (copyDomains {u} D))
    (par : G.parent = id) (bad : ¬ ∃ s, NetworkSolution child (copyDomains {u} E) s) :
    ∃ v, Occurs net v ∧ v ≠ u ∧ Occurs child (copySide {u} false v) := by
  classical
  obtain ⟨r,i,hu⟩ := occ
  obtain ⟨x,hx,rest,_,_⟩ := cr.2 r
  obtain ⟨t,valid,eqn⟩ := one _ (x u).property r i hu
  let k₀ : T2Index H u θ φ := .inl (.inl r)
  let b := decide ((net r).mentions u ∧ (H.con r u).r = φ.r)
  have orig : t2Rows H u θ φ k₀ = .original r b := by
    by_cases h : (net r).mentions u ∧ (H.con r u).r = φ.r <;> simp [t2Rows,k₀,b,h]
  have ok (k : T2Index H u θ φ) (ne : k ≠ k₀) : (t2Rows H u θ φ k).diagonalTest net w x := by
    rcases k with ((s | side) | other)
    · exact rest s fun e => ne (congrArg (fun p => Sum.inl (Sum.inl p)) e)
    · cases side <;> trivial
    · trivial
  obtain ⟨v,ov,away,hv⟩ := retained_copy_variable orig G par bad x hx ok (· ≠ u) valid (by
    intro j h
    have e : (net r).scope j = u := Classical.byContradiction h
    exact (congrArg x.values e).trans (eqn.symm.trans (valid.2.2 i j (hu.trans e.symm))))
  exact ⟨v,ov,away,copySide_agree (S := ({u} : Set V)) away b false ▸ hv⟩

/-- The common-variable conclusion of 9.14 after an unsatisfiable T1/T3
step. A crucial witness for an inside table passes its copied cover and
every other original table. Thus some occurrence of its old side survives. -/
theorem t3_shared_variable [DecidableEq A] (Ω : Set J)
    (irr : ∀ r v, (net r).mentions v → IrreducibleCongruence (H.con r v))
    (cr : CrucialIn net D E w) {r : J} (hr : r ∈ Ω) {t} (valid : (net r).Valid D t)
    {child : L → Table (CopyVar (H.minVars Ω)) A}
    (G : ExpandedCover (T3Network H Ω irr) (copyDomains (H.minVars Ω) D) child (copyDomains (H.minVars Ω) D))
    (par : G.parent = id) (bad : ¬ ∃ s, NetworkSolution child (copyDomains (H.minVars Ω) E) s) :
    ∃ v, Occurs net v ∧ Occurs child (copySide (H.minVars Ω) false v) := by
  classical
  obtain ⟨x,hx,rest,_,cover⟩ := cr.2 r
  let k₀ : T3Index H Ω := .inl (.inl r)
  have orig : t3Rows H Ω irr k₀ = .original r false := by simp [t3Rows,k₀,hr]
  have ok (k : T3Index H Ω) (ne : k ≠ k₀) : (t3Rows H Ω irr k).diagonalTest net w x := by
    rcases k with ((s | s) | (d | d))
    · exact rest s fun e => ne (congrArg (fun p => Sum.inl (Sum.inl p)) e)
    · change (net s.val).view x ∈ relationCover _ ((net s.val).typedRows D)
      by_cases e : s.val = r
      · rw [e]; exact cover
      · exact subset_relationCover _ _ (rest s.val e)
    · trivial
    · trivial
  obtain ⟨v,ov,_,hv⟩ := retained_copy_variable orig G par bad x hx ok (fun _ => True) valid
    (fun _ no => (no trivial).elim)
  exact ⟨v,ov,hv⟩

end ZhukCSP
