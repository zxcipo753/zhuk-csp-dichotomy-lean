import ZhukCSP.FamilyCutRepair

namespace ZhukCSP

open StrategyStage

/-- Finite literal covered subnetworks on a common boundary. Each selected
relation has a key tuple and satisfies the parallelogram property for every
partition. The exterior and the full family have no simultaneous assignment. -/
def RectangularKeyFamily (N : J → Table B A) (U : L → Table (B ⊕ H) A) (D : Domains (B ⊕ H) A) :=
  ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (F : K → CopyFormula B),
    let Q := fun k => (F k).defines (boundaryRelation U D)
    let X := {a : (i : B) → DomainAt D (.inl i) | ∀ j, (N j).Satisfied (fun i => (a i).val)}
    (¬ ∃ a ∈ X, ∀ k, a ∈ Q k) ∧ ∀ k, CoordinateSubdirect (Q k) ∧
      (∃ a ∈ X, KeyTuple (Q k) a ∧ ∀ l, l ≠ k → a ∈ Q l) ∧ ∀ cut, cornerExtension cut (Q k) = Q k

variable {J L B H A : Type} [Fintype J] [Fintype L] [Fintype B] [Fintype H] [Fintype A]
    {N : J → Table B A} {U : L → Table (B ⊕ H) A} {P S : StrategyStage (B ⊕ H) A m}

/-- The rectangular-key-subconstraint conclusion of 9.5 for all cuts.
The 9.7 hypothesis is bounded independently of the size of the covering
formulas. This version charges the exterior shapes and the nonsingleton subdomains of the terminal fibers. -/
theorem rectangular_key_family_of_subdomain_safety
    (p : Prefix (OneOn (CornerNetwork.base N U)) P S) (hist : MinimalHistory P S)
    (cc : CycleConsistent (CornerNetwork.base N U) P.domains) (irr : Irreducible (CornerNetwork.base N U) P.domains)
    {w} (uniform : P.InducedBy w) (sd : S.SubdirectAt id (assignmentRows U))
    (ext : ∃ a : (i : B) → DomainAt S.domains (.inl i), ∀ j, (N j).Satisfied (fun i => (a i).val))
    (bad : ¬ ∃ s, NetworkSolution (CornerNetwork.base N U) S.domains s)
    {bound} (safe : SafeRestrictionBelow A m bound) (size : replacementRank S.domains < bound) :
    RectangularKeyFamily N U S.domains := by
  classical
  let D := S.domains
  let R := boundaryRelation U D
  let X := {a : (i : B) → DomainAt D (.inl i) | ∀ j, (N j).Satisfied (fun i => (a i).val)}
  have dir : CoordinateSubdirect R := by
    intro i a
    obtain ⟨s,hs,fit,e⟩ := sd.2 (.inl i) a
    exact ⟨fun j => ⟨s (.inl j),fit _⟩,(boundaryRelation_iff _).mpr ⟨s,⟨fit,hs⟩,fun _ => rfl⟩,Subtype.ext e⟩
  have miss : Disjoint X R := by
    apply Set.disjoint_left.mpr
    intro a ha inR
    obtain ⟨s,hs,e⟩ := (boundaryRelation_iff _).mp inR
    apply bad
    refine ⟨s,hs.1,fun r => ?_⟩
    cases r with
    | inl j => exact (congrArg (N j).Satisfied (funext e)).mpr (ha j)
    | inr j => exact hs.2 j
  obtain ⟨K,fin,inh,F,none,each⟩ := separating_key_subnetworks U D X dir ext miss
  refine ⟨K,fin,inh,F,none,fun k => ?_⟩
  obtain ⟨sub,_,a,ha,key,others,corners⟩ := each k
  refine ⟨sub,⟨a,ha,key,others⟩,fun cut => Set.Subset.antisymm ?_ (cornerExtension_contains ..)⟩
  by_contra fails
  let G (i : {l : K // l ≠ k}) := F i.val
  obtain ⟨b,hb,fk,rest⟩ := CopyFamily.repair_family_cut G (F k) cut p hist cc irr uniform sd safe size
    ha (fun i => others i.val i.property) (corners cut fails)
  exact none ⟨b,hb,fun l => by
    by_cases eqn : l = k
    · exact eqn ▸ fk
    · exact rest ⟨l,eqn⟩⟩

/-- The ordinary strictly smaller-rank induction hypothesis suffices if
every terminal fiber is smaller than one original fiber. This includes a
proper minimal reduction from a single common domain shape. -/
theorem rectangular_key_family_below_lost_domain
    (p : Prefix (OneOn (CornerNetwork.base N U)) P S) (hist : MinimalHistory P S)
    (cc : CycleConsistent (CornerNetwork.base N U) P.domains) (irr : Irreducible (CornerNetwork.base N U) P.domains)
    {w} (uniform : P.InducedBy w) (sd : S.SubdirectAt id (assignmentRows U))
    (ext : ∃ a : (i : B) → DomainAt S.domains (.inl i), ∀ j, (N j).Satisfied (fun i => (a i).val))
    (bad : ¬ ∃ s, NetworkSolution (CornerNetwork.base N U) S.domains s)
    (safe : SafeRestrictionBelow A m (shapeRank (domainShapes P.domains)))
    (v : B ⊕ H) (drop : ∀ i, (rawDomain S.domains i).card < (rawDomain P.domains v).card) :
    RectangularKeyFamily N U S.domains :=
  rectangular_key_family_of_subdomain_safety p hist cc irr uniform sd ext bad safe ((replacementRank_le_all _).trans_lt (subdomainShapes_below_lost v drop))

end ZhukCSP
