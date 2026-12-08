import ZhukCSP.Theorem41PrimeBranch
import ZhukCSP.Theorem44PrimeIncidence

namespace ZhukCSP.Simplified

variable [Fintype A] {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) (m+2)}

/-- Cruciality as an actual all-weaker table. Each weakened assignment
also satisfies the other rows and lies in the specified reduction. -/
def CrucialRows (net : J → Table V A) (D : Domains V A) (w : ∀ v, Op (DomainAt D v) k)
    (box : Set (DomainAssignment D)) : Prop :=
  (¬ ∃ x ∈ box, x ∈ tableSolutions net D) ∧ ∀ r, ∃ x ∈ box,
    (∀ j, j ≠ r → (net j).Satisfied x.values) ∧ ((net r).cover w).Satisfied x.values

theorem row_witness_of_crucial {box : Set (DomainAssignment D)} (crucial : CrucialRows net D w box) (r : J) :
    ∃ z ∈ relationCover (singleAlg (piOp fun l => w ((net r).scope l))) ((net r).typedRows D), z ∉ (net r).typedRows D := by
  obtain ⟨x,hx,others,all⟩ := crucial.2 r
  refine ⟨(net r).view x,((net r).mem_onScope _ _).mp all,fun h => crucial.1 ⟨x,hx,fun j => ?_⟩⟩
  by_cases eqn : j = r
  · subst j; exact h
  · exact others j eqn

theorem all_weaker_of_cover {C : V → Set A} {r : J} (i : Fin (net r).arity)
    {x : DomainAssignment D} (inside : ∀ v, (x v).val ∈ C v)
    (others : ∀ j, j ≠ r → (net j).Satisfied x.values) (all : ((net r).cover w).Satisfied x.values) :
    HitsAllWeakenings net D w C r i :=
  ⟨x,inside,others,fun _ cl sub proper => cover_implies_split i
    (((net r).mem_onScope _ ((net r).view x)).mp all) cl sub proper⟩

/-- The (1c) contradiction in 41(2). The crucial network may be larger
than its connected linked subinstance. Every internal bridge is derived
from a witness in the whole network. No subdirectness of solutions is needed. -/
theorem crucial_cover_excludes_linked_subinstance [Fintype V] (one : OneConsistent net D)
    (tables : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v))
    {B : ∀ v, Set (DomainAt D v)} (cl : ∀ v, IsSubuniverse (singleAlg (w v)) (B v))
    {U : ∀ v, Set (B v)} (abs : ∀ v, Absorbing (singleAlg (subOp (cl v))) (U v) Set.univ)
    (old : ∃ x ∈ tableSolutions net D, ∀ v, x v ∈ B v)
    (crucial : CrucialRows net D w {x | ∀ v, ∃ h : x v ∈ B v, (⟨x v,h⟩ : B v) ∈ U v})
    (Ω : Set J) (H : RectangularIncidences (fun r : Ω => net r.val) D w)
    (cc : CycleConsistent (fun r : Ω => net r.val) D) (conn : ConnectedIncidences H)
    (r : Ω) (i : Fin (net r.val).arity) : ¬ InstanceLinked (fun r : Ω => net r.val) D := by
  intro linked
  obtain ⟨irr,p,hp,hi,⟨label⟩⟩ := critical_prime_incidence H cc linked conn (fun r => tables r.val) hw
    (fun r => row_witness_of_crucial crucial r.val) r i
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,inside,others,all⟩ := crucial.2 r.val
  have hits := all_weaker_of_cover (C := fun v => Subtype.val '' (Subtype.val '' U v : Set (DomainAt D v))) i
    (fun v => by obtain ⟨e,he⟩ := inside v; exact ⟨x v,⟨⟨x v,e⟩,he,rfl⟩,rfl⟩) others all
  obtain ⟨s,sol,good⟩ := safe_at_prime_incidence tables one r.val i (H.rect r i) irr label hi cl abs old hits
  exact crucial.1 ⟨s,good,sol⟩

end ZhukCSP.Simplified
