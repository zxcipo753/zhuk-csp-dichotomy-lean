import ZhukCSP.PartialParameterPins
import ZhukCSP.TranslatedParameterFibres

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Fintype A] {S : StrategyStage V A m} {N : J → Table V A}

/-- In a solution-subdirect network, the last missing scalar pin gives a
prime label at any irreducible rectangular incidence whose weakening
reaches the prescribed parameter class. This uses no walk hypothesis. -/
theorem missing_scalar_incidence (P : ∀ v, LinearQuotientChart (domainAlg S.special v))
    (cl : ∀ r, (N r).CompatibleOn S.domains S.op) (sd : SolutionsSubdirect N S.domains)
    (old : (tableSolutions N S.domains).Nonempty) (q : (v : V) → (P v).group)
    (miss : ¬ ∃ x ∈ tableSolutions N S.domains, readClasses P x=q)
    (r : J) (h : Fin (N r).arity) (rect : RectangularAt ((N r).splitRow S.domains h))
    (irr : IrreducibleCongruence (rectangularCongruence ((N r).compatible_splitRow h (cl r))
      (splitRow_left_total (one_of_solution_subdirect sd) r h) rect))
    (weak : ∃ x : DomainAssignment S.domains, readClasses P x=q ∧
      (∀ j, j≠r → (N j).Satisfied x.values) ∧ ((N r).cover S.op).Satisfied x.values) :
    ∃ p, p.Prime ∧ Idempotent (sumOp (K := ZMod p) (m+2)) ∧
      Nonempty (PrimeBridgeLabel (rectangularCongruence ((N r).compatible_splitRow h (cl r))
        (splitRow_left_total (one_of_solution_subdirect sd) r h) rect) p) := by
  classical
  let _ (v) : Nonempty (DomainAt S.domains v) := ⟨(P v).origin⟩
  let _ (v) : Fintype (P v).Index := (P v).finite
  let I := (v : V) × (P v).Index
  choose a ea using fun v => (q v).property
  let atPin (x : DomainAssignment S.domains) (j : I) :=
    ((P j.1).coord j.2).label (x j.1) = ((P j.1).coord j.2).label (a j.1)
  have atAll (x : DomainAssignment S.domains) : (∀ i, atPin x i) ↔ readClasses P x=q :=
    ⟨fun h => funext (fun v => Subtype.ext ((funext (fun i => h ⟨v,i⟩)).trans (ea v))),
     fun e ⟨v,i⟩ => congrFun ((congrArg Subtype.val (congrFun e v)).trans (ea v).symm) i⟩
  let fails (M : Finset I) := ¬ ∃ x ∈ tableSolutions N S.domains, ∀ j ∈ M, atPin x j
  have top : fails Finset.univ := fun ⟨x,sx,all⟩ => miss ⟨x,sx,(atAll x).mp (fun j => all j (Finset.mem_univ _))⟩
  obtain ⟨M,_,minimal⟩ := Finite.exists_le_minimal top
  obtain ⟨⟨z,i⟩,hz⟩ : M.Nonempty := by
    by_contra! no
    obtain ⟨x,sx⟩ := old
    exact minimal.1 ⟨x,sx,fun j hj => (Finset.notMem_empty j (no ▸ hj)).elim⟩
  let j : I := ⟨z,i⟩
  let B (v : V) := (P v).partialBox (a v) {k | (⟨v,k⟩ : I) ∈ M.erase j}
  have bx (x : DomainAssignment S.domains) :
      (∀ v, x v ∈ (B v).elts) ↔ ∀ k ∈ M.erase j, atPin x k :=
    ⟨fun h ⟨v,i⟩ e => h v i e,fun h v i e => h ⟨v,i⟩ e⟩
  obtain ⟨x,sx,before⟩ := Classical.not_not.mp (show ¬ fails (M.erase j) from
    fun h => Finset.notMem_erase j M (minimal.2 h (Finset.erase_subset ..) hz))
  have kill (y : DomainAssignment S.domains) (sy : y ∈ tableSolutions N S.domains)
      (prev : ∀ v, y v ∈ (B v).elts) (last : atPin y j) : False :=
    minimal.1 ⟨y,sy,fun k hk => if e : k=j then e ▸ last else (bx y).mp prev k (Finset.mem_erase.mpr ⟨e,hk⟩)⟩
  let c := (P z).coord i
  obtain ⟨U,st,mem⟩ := coordinate_parent_step c (B z) ⟨a z,fun _ _ => rfl⟩
    ⟨x z,(bx x).mpr before z,fun e => kill x sx ((bx x).mpr before) e⟩
  obtain ⟨y,ey,rest,row⟩ := weak
  have by' := (bx y).mpr (fun k _ => (atAll y).mpr ey k)
  have res := table_pin_incidence S.special cl sd r h rect B (fun v => (P v).partialBox_root ..) z st
    ⟨x,sx,(bx x).mpr before⟩ (fun ⟨t,sol,bt,ut⟩ => kill t sol bt ((mem _).mp ut).2)
    ⟨y,by',(mem _).mpr ⟨by' z,(atAll y).mpr ey j⟩,rest,row⟩ irr
  obtain ⟨_,F,_⟩ := res.2 .linear rfl
  exact ⟨c.prime,c.primality,(special_wnu_image (S.special z) c.hom c.onto).1.2.1,
    ⟨coordinate_bridge_label (X := domainAlg S.special z)
      (Y := domainAlg S.special ((N r).scope h)) c F⟩⟩

end ZhukCSP.Simplified
