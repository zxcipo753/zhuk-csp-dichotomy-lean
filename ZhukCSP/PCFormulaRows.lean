import ZhukCSP.PCIdentifications
import ZhukCSP.PCProductFactors
import ZhukCSP.MinimalPathProjection
import ZhukCSP.StrategyCarriers

namespace ZhukCSP.StrategyStage.OccurrenceFormula

variable {V A : Type} [Fintype A] {S : StrategyStage V A m}

theorem special_pi_all {I : Type} {B : I → Type} {v : ∀ i, Op (B i) (m+2)}
    (hw : ∀ i, SpecialWNU (v i)) : SpecialWNU (piOp v) := by
  cases isEmpty_or_nonempty I with
  | inr _ => exact special_wnu_pi hw
  | inl _ => exact ⟨⟨by omega,fun _ => Subsingleton.elim ..,fun _ _ _ _ => Subsingleton.elim ..⟩,
      fun _ _ _ => Subsingleton.elim ..⟩

noncomputable abbrev witnesses (F : OccurrenceFormula S) : StrategyCarrier m :=
  ⟨{x : (i : F.Pos) → DomainAt S.domains (F.label i) // (fun i => (x i).val) ∈ F.rows},
    Fintype.ofFinite _,subOp F.closed,special_wnu_subOp (special_pi_all (fun i => S.special (F.label i))) F.closed⟩

def values (F : OccurrenceFormula S) (x : F.witnesses) (i : F.Pos) := (x.val i).val
def box (F : OccurrenceFormula S) (E : Domains V A) : Set F.witnesses := {x | ∀ i, (F.label i,F.values x i) ∈ E}
def BoxPC (F : OccurrenceFormula S) (E : Domains V A) := PCSubuniverse F.witnesses.op (F.box E)

def witness (F : OccurrenceFormula S) {D : Domains V A} (le : D ⊆ S.domains)
    {x} (h : F.Holds D x) : F.witnesses := ⟨fromTuple x (fun i => le (h.2 i)),h.1⟩

def coord (F : OccurrenceFormula S) (i : F.Pos) {v : V} (e : F.label i = v) (x : F.witnesses) :
    DomainAt S.domains v := ⟨F.values x i,e ▸ (x.val i).property⟩

theorem coord_hom' (F : OccurrenceFormula S) (i : F.Pos) {v} (e : F.label i = v) :
    AlgHom (singleAlg F.witnesses.op) (singleAlg (S.op v)) (F.coord i e) := by subst v; exact fun _ _ => rfl

theorem pc_of_subdirect (F : OccurrenceFormula S) {E : Domains V A} (red : MinimalDomainStep S E)
    (kind : red.kind = .pc) (onto : ∀ i (a : DomainAt S.domains (F.label i)), ∃ x : F.witnesses, x.val i = a)
    (hit : (F.box E).Nonempty) : F.BoxPC E := by
  classical
  have typed (i : F.Pos) : StrategyKind.Block .pc (S.op (F.label i)) (domainFiber S.domains E (F.label i)) := by
    have h := (red.minimal (F.label i)).1.2; rw [kind] at h; exact h
  exact StrategyKind.box (K := .pc) F.witnesses.special (fun i => S.special (F.label i))
    (fun i => F.coord_hom' i rfl) onto typed hit

theorem reduced_coord (F : OccurrenceFormula S) {E : Domains V A} (red : MinimalDomainStep S E)
    (kind : red.kind = .pc) (pc : F.BoxPC E) (i : F.Pos) {v} (e : F.label i = v)
    (onto : Function.Surjective (F.coord i e)) (hit : (F.box E).Nonempty) {a : A} (ha : (v,a) ∈ E) :
    ∃ x ∈ F.box E, F.values x i = a := by
  classical
  let : Fintype F.witnesses := F.witnesses.finite
  have U := pc_image_block F.witnesses.special (S.special v) (red.centerFree kind v)
    (red.binaryFree (.inr kind) v) (F.coord_hom' i e) onto pc hit
  have mini := red.minimal v; rw [kind] at mini
  have sub : F.coord i e '' F.box E ⊆ domainFiber S.domains E v := by
    rintro _ ⟨x,h,rfl⟩; exact (congrArg (fun w => (w,F.values x i) ∈ E) e).mp (h i)
  have back : domainFiber S.domains E v ⊆ F.coord i e '' F.box E := mini.2 ⟨hit.image _,U⟩ sub
  obtain ⟨x,h,ex⟩ := back (a := ⟨a,red.subset ha⟩) ha
  exact ⟨x,h,congrArg Subtype.val ex⟩

end ZhukCSP.StrategyStage.OccurrenceFormula
