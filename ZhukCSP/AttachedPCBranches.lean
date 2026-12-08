import ZhukCSP.AttachedPCWitnesses
import ZhukCSP.NonlinearRowTypes

namespace ZhukCSP.Simplified.CrucialAttachment

variable {V J A Q : Type} [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}
    {u : V} {L : CompatibleCover net S} {key : A → Q} {q : Q} (H : CrucialAttachment L u key q)

/-- A subdirect linear core remains subdirect after attaching its trees.
Its copied linear row cannot be crucial for the simultaneous PC class. -/
theorem connected_pc_impossible (one : OneConsistent net S.domains) [∀ v, Nonempty (DomainAt S.domains v)]
    {C : Subalg (domainAlg S.special u)} (step : Step (.factor .pc) C (Subalg.full _))
    (pin : ∀ a : DomainAt S.domains u, a ∈ C.elts ↔ key a.val = q)
    (sd : SolutionsSubdirect H.F.child H.F.domains) (old : (L.spectrum u key).Nonempty)
    (r : H.F.Rows) (i : Fin (H.F.child r).arity) (rect : RectangularAt ((H.F.child r).splitRow H.F.domains i))
    (lin : LinearEquality (factorOfCongruence (domainAlg H.F.map.stage.special _)
      (rectangularCongruence ((H.F.child r).compatible_splitRow i (H.F.closed r)) (splitRow_left_total (one_of_solution_subdirect sd) r i) rect)).target) :
    False := by
  classical
  let W := H.cover
  let _ := W.finiteVars; let _ := Fintype.ofFinite W.Vars
  obtain ⟨b,old⟩ := old
  obtain ⟨s,sol,_⟩ := H.spectrum_inclusion old
  let _ (v : W.Vars) : Nonempty (DomainAt W.map.stage.domains v) := ⟨⟨s v,sol.1 v⟩⟩
  have total := H.F.forest_subdirect H.tree (L.map.oneConsistent one) sd
  obtain ⟨R,linear,_,_⟩ := H.root_incidence (one_of_solution_subdirect sd) (one_of_solution_subdirect total) r i rect
  obtain ⟨U,steps,box⟩ := cover_pc_class_box W u step key q pin
  have no := linear_row_excludes_nonlinear_pins W.map.stage.special W.closed total (.inl r) i R
    (fun v => Subalg.full _) U (fun _ => .refl _) (fun v => (steps v).imp_right (fun e => ⟨_,Or.inl rfl,e⟩))
    ⟨fun v => ⟨s v,sol.1 v⟩,sol.2,fun _ => trivial⟩
    (fun ⟨x,sx,pins⟩ => H.misses_class ⟨x.values,⟨fun v => (x v).property,sx⟩,fun v => (box v _).mp (pins v)⟩) (linear lin)
  obtain ⟨x,pins,rest,all⟩ := H.weakened_at_class r
  exact no ⟨x,fun v => (box v _).mpr (pins v),rest,all⟩

/-- For a linked non-subdirect component only the copied prime row is
needed. Maximality is taken among coverings of the actual original network. -/
theorem covered_pc_impossible {G : Factor (domainAlg S.special u)} [Nonempty (DomainAt S.domains u)]
    {key : A → G.target} {q : G.target} (H : CrucialAttachment L u key q)
    (cc : CycleConsistent net S.domains) (ty : DividingType.pc.matches G.target)
    (star : ∀ a b, congruenceStar (equalityCongruence (algebra G.target)) a b) (free : BACFree G.target)
    (read : ∀ a : DomainAt S.domains u, key a.val = G.map a)
    (old : (L.spectrum u key).Nonempty) (out : q ∉ L.spectrum u key)
    (maximal : ∀ N : CompatibleCover net S, L.spectrum u key ⊆ N.spectrum u key →
      (∃ d ∈ N.spectrum u key, d ∉ L.spectrum u key) → N.spectrum u key = Set.univ)
    (Ω : Set H.F.Rows) (P : RectangularIncidences (fun j : Ω => H.F.child j.val) H.F.domains H.F.map.stage.op)
    (conn : ConnectedIncidences P) (lk : InstanceLinked (fun j : Ω => H.F.child j.val) H.F.domains)
    (missing : ¬ SolutionsSubdirect (fun j : Ω => H.F.child j.val) H.F.domains) : False := by
  have cyc := (L.map.comp (H.F.onRows Ω)).cycleConsistent cc
  obtain ⟨d,y,sy,pins⟩ := old
  have sol := H.F.map.solution sy
  obtain ⟨r,⟨i⟩⟩ := incidence_of_missing_solution ⟨_,sol.1,fun j : Ω => sol.2 j.val⟩ missing
  obtain ⟨irr,p,hp,hi,⟨lab⟩⟩ := critical_prime_incidence P cyc lk conn (fun j => H.F.closed j.val) H.F.map.stage.special
    (fun j => row_witness_of_crucial H.bad j.val) r i
  let _ : Fact p.Prime := ⟨hp⟩
  have one := (L.map.comp H.F.map).oneConsistent cc.1
  have base := H.cover.map.oneConsistent cc.1
  obtain ⟨R,_,irred,labels⟩ := H.root_incidence one base r.val i (P.rect r i)
  obtain ⟨label⟩ := labels p lab
  exact H.misses_class (H.cover.lift_at_maximal_spectrum u L G ty star free key read
    ⟨d,H.spectrum_inclusion ⟨y,sy,pins⟩⟩ H.spectrum_inclusion maximal base (.inl r.val) i R
    (irred irr) label hi q out (H.weakened_at_class r.val))

end ZhukCSP.Simplified.CrucialAttachment
