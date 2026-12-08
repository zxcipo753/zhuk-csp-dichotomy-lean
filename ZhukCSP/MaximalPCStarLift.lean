import ZhukCSP.LocalTreeHistories
import ZhukCSP.CoverRowEnlargement
import ZhukCSP.CopiedPCClassLifting
import ZhukCSP.Theorem44PrimeIncidence

namespace ZhukCSP.Simplified.CompatibleCover

variable {V J A : Type} [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}
    (W : CompatibleCover net S) (u : V)

def copyValue (i : {v // W.map.parent v = u}) (x : DomainAssignment W.domains) : DomainAt S.domains u :=
  ⟨(x i.val).val,(congrArg (fun j => (j,(x i.val).val) ∈ S.domains) i.property).mp ((W.map.domain _ _).mp (x i.val).property)⟩

theorem copyValue_hom (i : {v // W.map.parent v = u}) : AlgHom (singleAlg (piOp W.map.stage.op)) (singleAlg (S.op u))
    (W.copyValue u i) := by
  obtain ⟨v,rfl⟩ := i; exact fun _ _ => rfl

/-- At a maximal proper class spectrum, one all-weaker witness in a
missing class supplies all class labels for the split prime relaxation.
The zero-label conclusion concerns the unweakened, tree-augmented cover. -/
theorem lift_at_maximal_spectrum [Nonempty (DomainAt S.domains u)] (L : CompatibleCover net S)
    (F : Factor (domainAlg S.special u)) (ty : DividingType.pc.matches F.target)
    (star : ∀ a b, congruenceStar (equalityCongruence (algebra F.target)) a b) (free : BACFree F.target)
    (key : A → F.target) (keyOn : ∀ a : DomainAt S.domains u, key a.val = F.map a)
    (old : (W.spectrum u key).Nonempty) (inc : L.spectrum u key ⊆ W.spectrum u key)
    (maximal : ∀ N : CompatibleCover net S, L.spectrum u key ⊆ N.spectrum u key →
      (∃ q ∈ N.spectrum u key, q ∉ L.spectrum u key) → N.spectrum u key = Set.univ)
    (one : OneConsistent W.child W.domains) (r : W.Rows) (i : Fin (W.child r).arity)
    (rect : RectangularAt ((W.child r).splitRow W.domains i))
    (irr : IrreducibleCongruence (rectangularCongruence ((W.child r).compatible_splitRow i (W.closed r))
      (splitRow_left_total one r i) rect))
    (lab : PrimeBridgeLabel (rectangularCongruence ((W.child r).compatible_splitRow i (W.closed r))
      (splitRow_left_total one r i) rect) p) [Fact p.Prime] (hi : Idempotent (sumOp (K := ZMod p) (m+2)))
    (q : F.target) (absent : q ∉ L.spectrum u key)
    (weaken : ∃ x : DomainAssignment W.domains, (∀ v, W.map.parent v = u → key (x v).val = q) ∧
      (∀ j, j ≠ r → (W.child j).Satisfied x.values) ∧ ((W.child r).cover W.map.stage.op).Satisfied x.values) :
    q ∈ W.spectrum u key := by
  classical
  obtain ⟨x,pins,others,all⟩ := weaken
  let N := W.enlargeRow r
  have hit : q ∈ N.spectrum u key := ⟨x.values,⟨fun v => (x v).property,
    (W.enlarged_solution r x).mpr ⟨others,all⟩⟩,pins⟩
  have total := maximal N (inc.trans (W.spectrum_enlarge r u key)) ⟨q,hit,absent⟩
  obtain ⟨Z,hZ⟩ := prime_occurrence W.closed one r i rect lab
  obtain ⟨cw,sub,strict⟩ := rectangular_star_weakening _ _ _ irr
  have pinsOf (s : DomainAssignment W.domains) (d : F.target) :
      (∀ v, W.map.parent v = u → key (s v).val = d) ↔ ∀ j, F.map (W.copyValue u j s) = d :=
    ⟨fun h j => (keyOn _).symm.trans (h j.val j.property),fun h v e => (keyOn (W.copyValue u ⟨v,e⟩ s)).trans (h _)⟩
  obtain ⟨b,s,ss,bs⟩ := old
  let b' : DomainAssignment W.domains := fun v => ⟨s v,ss.1 v⟩
  have coverage (d : F.target) : ∃ y z, Z.rel y z ∧ ∀ j, F.map (W.copyValue u j y) = d := by
    obtain ⟨t,ts,td⟩ := Set.eq_univ_iff_forall.mp total d
    let y : DomainAssignment W.domains := fun v => ⟨t v,ts.1 v⟩
    obtain ⟨rest,weak⟩ := (W.enlarged_solution r y).mp ts.2
    have raw := ((W.child r).mem_onScope _ ((W.child r).view y)).mp weak
    obtain ⟨z,hz⟩ := (hZ y).mpr ⟨rest,cover_implies_split i raw cw sub strict⟩
    exact ⟨y,z,hz,(pinsOf y d).mp td⟩
  obtain ⟨a,sa,qa⟩ := zero_lift_shared_pc_class F ty star free (fun j => W.copyValue_hom u j) Z hi
    ⟨b,b',ss.2,(pinsOf b' b).mp bs⟩ coverage q
  exact ⟨fun v => (a v).val,⟨fun v => (a v).property,sa⟩,(pinsOf a q).mpr qa⟩

end ZhukCSP.Simplified.CompatibleCover
