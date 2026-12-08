import ZhukCSP.SynchronizedMarkedAssembly

namespace ZhukCSP.Simplified

variable {J V A : Type} [Fintype A] {N : J → Table V A} {S : StrategyStage V A m}

/-- A marked expanded cover carries the literal linked component on which
subdirectness fails. Its cruciality may depend on the chosen box. -/
structure MarkedCover (N : J → Table V A) (S : StrategyStage V A m) extends CompatibleCover N S where
  mark : Set Rows
  normal : ∀ k ∈ mark, Function.Injective (child k).scope
  inc : RectangularIncidences (fun r : mark => child r.val) domains map.stage.op
  connected : ConnectedIncidences inc
  linked : InstanceLinked (fun r : mark => child r.val) domains
  missing : ¬ SolutionsSubdirect (fun r : mark => child r.val) domains

open Synchronized

/-- Given a marked covering at each class left by the other weakenings,
the finite descent assembles a single marked crucial covering in the parent
box. The last class is realized by all preceding coverings. -/
theorem descend_marked_covers {I Q : Type} [Finite I] [Fintype Q] [Fintype J] [DecidableEq V] [DecidableEq A]
    (base : I → CompatibleCover N S) (z : V) (key : A → Q)
    (op : Op Q (m+2)) (hom : AlgHom (singleAlg (S.op z)) (singleAlg op) (fun a => key a.val))
    (cl : ∀ r, (N r).CompatibleOn S.domains S.op) (B : ∀ v, Subalg (domainAlg S.special v)) :
    let D := boxDomains S.domains (fun v => (B v).elts)
    let E := fun q => enforce N (anchorBox D z key q)
    let ok := {q | ∀ j, bottomFeasible (base j) (E q)}
    ok.Nonempty → (∀ q ∈ ok, ∃ a, (z,a) ∈ E q) →
    (∀ q ∈ ok, ∃ F : MarkedCover N S, CrucialRows F.child F.domains F.map.stage.op
      {x | ∀ v, (F.map.parent v,(x v).val) ∈ E q}) →
    CrucialCoverAlternative N S (fun v => (B v).elts) := by
  classical
  intro D E ok hit anchor pick
  choose F crucial using fun q : ok => pick q.val q.property
  let spec (j : ok) := {q | bottomFeasible (F j).toCompatibleCover (E q)}
  have no (j : ok) : j.val ∉ spec j := by
    rintro ⟨s,dom,sol⟩
    let x : DomainAssignment (F j).domains := fun v => ⟨s v,((F j).map.domain _ _).mpr
      ((Finset.filter_subset ..) ((mem_anchorBox z key _ _).mp ((enforce_spec N _).1 (dom v))).1)⟩
    exact (crucial j).1 ⟨x,dom,sol⟩
  obtain ⟨before,last,q,hq,prev,eqn,_,empty⟩ := class_cover_sequence ok spec
    (fun j q => j.val=q) hit (fun q h => ⟨⟨q,h⟩,rfl,no _⟩)
  obtain ⟨a,ha⟩ := anchor q hq
  obtain ⟨da,ka⟩ := (mem_anchorBox z key _ _).mp ((enforce_spec N _).1 ha)
  have aq : key a = q := ka rfl
  let K : Option (I ⊕ Fin before.length) → CompatibleCover N S
    | none => (F last).toCompatibleCover
    | some (.inl i) => base i
    | some (.inr j) => (F (before.get j)).toCompatibleCover
  apply assemble_marked K z key op hom cl B none (F last).mark (F last).normal (F last).inc
    (F last).connected (F last).linked (F last).missing
  · rintro ⟨b,_,all⟩
    exact empty ⟨key b,fun i => all (some (.inl i)),fun j hj => by
      obtain ⟨k,ek⟩ := List.get_of_mem hj; exact ek ▸ all (some (.inr k)),all none⟩
  · exact da
  · rintro (_ | (i | j)) ne
    · exact (ne rfl).elim
    · exact aq.symm ▸ hq i
    · exact aq.symm ▸ prev _ (List.get_mem ..)
  · intro r _
    exact (eqn.trans aq.symm) ▸ (crucial last).2 r

end ZhukCSP.Simplified
