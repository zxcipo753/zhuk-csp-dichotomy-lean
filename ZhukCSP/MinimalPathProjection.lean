import ZhukCSP.PathFormulas

namespace ZhukCSP.StrategyStage

/-- The coordinate minimality and priority conditions of a minimal
one-of-four reduction on the parent algebras. -/
structure MinimalDomainStep [Finite A] (S : StrategyStage V A m) (E : Domains V A) where
  kind : StrategyKind (m+2)
  subset : E ⊆ S.domains
  binaryFree : kind = .linear ∨ kind = .pc → ∀ v, BinaryFree (singleAlg (S.op v))
  centerFree : kind = .pc → ∀ v, CenterFree (S.op v)
  minimal : ∀ v, Minimal (fun U => U.Nonempty ∧ DomainBlock kind (S.op v) U) (domainFiber S.domains E v)

namespace PathFormula

variable {V A : Type} [Fintype A] {S : StrategyStage V A m} {E : Domains V A} {u v : V}

theorem reduced_diagonal (P : PathFormula S u u) (red : MinimalDomainStep S E) (nk : red.kind ≠ .pc)
    (full : ∀ a, (u,a) ∈ S.domains → P.Connects S.domains a a)
    (hit : ∃ c, P.Connects E c c) (a : A) (ha : (u,a) ∈ E) : P.Connects E a a := by
  let F := P.equalEnds
  let port (_ : Unit) := P.start
  have old (z : Unit → A) (h : ∀ q, (F.label (port q),z q) ∈ S.domains) : F.Output S.domains port z := by
    have g := (P.equalEnds_output _ _).mpr (full (z ()) (P.start_label ▸ h ()))
    exact g
  obtain ⟨c,hc⟩ := hit
  obtain ⟨y,hy,_⟩ := (P.equalEnds_output _ _).mpr hc
  exact (P.equalEnds_output E a).mp (F.full_reduced red.subset nk (fun e => red.binaryFree (.inl e))
    red.minimal port old ⟨y,hy⟩ (fun _ => a) (fun _ => P.start_label ▸ ha))

theorem reduced_full (P : PathFormula S u v) (red : MinimalDomainStep S E) (nk : red.kind ≠ .pc)
    (full : ∀ a b, (u,a) ∈ S.domains → (v,b) ∈ S.domains → P.Connects S.domains a b)
    (hit : ∃ c d, P.Connects E c d) {a b : A} (ha : (u,a) ∈ E) (hb : (v,b) ∈ E) :
    P.Connects E a b := by
  let site (k : Bool) := if k then P.finish else P.start
  have old (z : Bool → A) (h : ∀ k, (P.label (site k),z k) ∈ S.domains) :
      P.Output S.domains site z := by
    obtain ⟨x,hx,l,r⟩ := full (z false) (z true) (P.start_label ▸ h false) (P.finish_label ▸ h true)
    exact ⟨x,hx,fun k => by cases k with | false => exact l | true => exact r⟩
  obtain ⟨_,_,x,hx,_,_⟩ := hit
  let z (k : Bool) := if k then b else a
  have pins (k) : (P.label (site k),z k) ∈ E := by
    cases k with
    | false => exact (congrArg (fun v => (v,a) ∈ E) P.start_label).mpr ha
    | true => exact (congrArg (fun v => (v,b) ∈ E) P.finish_label).mpr hb
  obtain ⟨y,hy,e⟩ := P.full_reduced red.subset nk (fun h => red.binaryFree (.inl h))
    red.minimal site old ⟨x,hx⟩ z pins
  exact ⟨y,hy,e false,e true⟩

end PathFormula
end ZhukCSP.StrategyStage
