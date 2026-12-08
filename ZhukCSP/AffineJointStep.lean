import ZhukCSP.AffineStrategyDomains

namespace ZhukCSP.StrategyStage

variable {J L V A : Type} [Fintype V] [Nonempty V] [Fintype A]
    {N : J → Table V A} {U : L → Table V A} {S T : StrategyStage V A m}
    {H : StrategyStage V A m → Prop} {O : Set V}

/-- The affine extension for the two networks in 9.9. Hidden variables
occur only on the interior side. The output includes the exact hidden
projections needed at the next iteration, the exterior assignment and
one-consistency of the union. -/
theorem case_two_joint_step (p : ProjectedPrefix H (assignmentRows U) id O S T)
    (sd : ∀ F, H F → F.SubdirectAt id (assignmentRows U)) (cl : ∀ F, H F → F.ClosedAt id (assignmentRows U))
    (bf : ∀ v, BinaryFree (singleAlg (T.op v)))
    (clN : ∀ r, (N r).CompatibleOn T.domains T.op) (oneN : OneConsistent N T.domains)
    {s : V → A} (sol : NetworkSolution N T.domains s) (exposed : ∀ r i, (N r).scope i ∈ O)
    {cut : Set O} (corner : (fun i : O => s i.val) ∈ cornerExtension cut (S.boundaryAt (assignmentRows U) id O)) :
    ∃ (F : StrategyStage V A m) (edge : Edge T F), edge.kind = .linear ∧
      (∀ i : O, domainFiber T.domains F.domains i.val = T.classBox (fromTuple s sol.1) i.val) ∧
      HiddenProjections (assignmentRows U) id O T F ∧ F.SubdirectAt id (assignmentRows U) ∧
      OneConsistent (Sum.elim N U) F.domains ∧
      ∃ t, NetworkSolution N F.domains t ∧ ∀ v ∈ O, t v = s v := by
  classical
  let a := fromTuple s sol.1
  obtain ⟨B,typed,vis,exactBox,proj⟩ := case_two_exact_box p sd cl (fun v => bf v) (fun i : O => a i.val) corner
  let E := boxDomains T.domains B
  have le : E ⊆ T.domains := Finset.filter_subset ..
  have fiber (v) : domainFiber T.domains E v = B v := Set.ext fun b => mem_boxDomains b
  have closed (v) : IsSubuniverse (singleAlg (T.op v)) (domainFiber T.domains E v) :=
    (fiber v).symm ▸ (typed v).2.1
  let F : StrategyStage V A m := ⟨E,inducedOp le closed,fun v =>
    special_wnu_of_injective (domainIncl_hom le closed v) (domainIncl_injective le v) (T.special v)⟩
  let edge : Edge T F := ⟨⟨le,domainIncl_hom le closed⟩,.linear,fun v => (fiber v).symm ▸ (typed v).2⟩
  have direct (v : V) (b : DomainAt E v) : ∃ x ∈ assignmentRows U, F.Fits id x ∧ x v = b.val := by
    let d := domainIncl le v b
    obtain ⟨x,hx,pins,e⟩ := (proj v d).mp ((mem_boxDomains d).mp b.property)
    exact ⟨fun j => (x j).val,hx,fun j => (mem_boxDomains _).mpr (pins j),congrArg Subtype.val e⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨b,hb⟩ := (typed v).1
  obtain ⟨x,hx,fx,_⟩ := direct v ⟨b.val,(mem_boxDomains b).mpr hb⟩
  have onto : SolutionsSubdirect U E := by
    intro j c hc; obtain ⟨t,ht,fit,e⟩ := direct j ⟨c,hc⟩; exact ⟨t,⟨fit,ht⟩,e⟩
  have oc := (subdirect_cycle_consistent onto).1
  obtain ⟨ocN,t,ht,agree⟩ := exterior_linear_box clN oneN sol bf (fun j => (typed j).1)
    exposed (fun j hj => vis ⟨j,hj⟩)
  refine ⟨F,edge,rfl,fun i => (fiber i.val).trans (vis i),?_,⟨⟨x,hx,fx⟩,direct⟩,?_,t,ht,agree⟩
  · intro i _ c; constructor
    · intro h
      obtain ⟨t,ht,fit,e⟩ := direct i ⟨c,h⟩
      exact ⟨t,ht,fun j => le (fit j),fun j _ => fit j,e⟩
    · rintro ⟨t,ht,fit,pins,e⟩
      let row := fromTuple t fit
      have h (j : O) : (primeKernel (T.op j.val)).r (row j.val) (a j.val) :=
        (congrArg (row j.val ∈ ·) (vis j)).mp ((mem_boxDomains (row j.val)).mp (pins j.val j.property))
      exact e ▸ (mem_boxDomains (row i)).mpr (((exactBox row ht).mpr h) i)
  · intro b h r; cases r with
    | inl k => exact ocN b h k
    | inr k => exact oc b h k

end ZhukCSP.StrategyStage
