import ZhukCSP.FullStarFactors
import ZhukCSP.PCStrategyPairs

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X]

/-- Translate a global PC block at the original carrier to the
polynomial-clone presentation used by the earlier strategy theorems. -/
theorem root_pc_subuniverse {C : Subalg X} (s : Step (.factor .pc) C (Subalg.full X)) :
    PCSubuniverse X.op C.elts := by
  obtain ⟨F,_,free,pc,q,eqn⟩ := root_pc_factor s
  exact eqn ▸ pc_hom_fiber F.target.special F.hom F.onto pc free.1 free.relational q

theorem root_multi_pc_subuniverse {C : Subalg X} (s : MultiStep .pc C (Subalg.full X)) :
    PCSubuniverse X.op C.elts := by
  obtain ⟨n,U,edges,all⟩ := s
  have eqn : C.elts = {a | ∀ j, a ∈ (U j).elts} :=
    Set.ext (fun a => (all a).trans ⟨And.right,fun h => ⟨trivial,h⟩⟩)
  exact eqn ▸ pc_finite_inter (fun j => root_pc_subuniverse (edges j))

/-- The root PC case of the pair obstruction in Corollary 22.
Every coordinate is a strict global dividing fibre in its own algebra.
The witness algebra need only project onto the input factors separately. -/
theorem root_pc_pairs {I : Type} [Fintype I] {Y : I → StrategyCarrier m} [∀ i, Nonempty (Y i)]
    (C : ∀ i, Subalg (Y i)) (st : ∀ i, Step (.factor .pc) (C i) (Subalg.full (Y i)))
    {M : Alg (oneOpSig (m+2)) A} [Nonempty A] {f : ∀ i, A → Y i}
    (hom : ∀ i, AlgHom M (algebra (Y i)) (f i)) (onto : ∀ i, Function.Surjective (f i))
    (pairs : ∀ i j, ∃ a, f i a ∈ (C i).elts ∧ f j a ∈ (C j).elts) : ∃ a, ∀ i, f i a ∈ (C i).elts := by
  classical
  choose F non free pc q eqn using fun i => root_pc_factor (st i)
  let g (i : I) := (F i).map ∘ f i
  let _ (i : I) : Nonempty (F i).target := ⟨q i⟩
  have hh (i) : AlgHom M (algebra (F i).target) (g i) :=
    fun s z => (congrArg (F i).map (hom i s z)).trans ((F i).hom s _)
  have pins i (a : A) : f i a ∈ (C i).elts ↔ g i a = q i := Set.ext_iff.mp (eqn i) (f i a)
  obtain ⟨a,all⟩ := realize_pc_pairs (fun i => (F i).target.special)
    (fun i => (free i).relational) (fun i => (free i).1) (fun i _ _ => Or.inl (pc i))
    hh (fun i => (F i).onto.comp (onto i)) q (fun i j => by
      obtain ⟨b,l,r⟩ := pairs i j; exact ⟨b,(pins i b).mp l,(pins j b).mp r⟩)
  exact ⟨a,fun i => (pins i a).mpr (all i)⟩

end ZhukCSP.Simplified
