import ZhukCSP.OneCoordinateShadow
import ZhukCSP.Theorem913Uniform

namespace ZhukCSP

/-- The first nonuniform subcase of 9.13. If a component link strictly
enlarges a table incidence, some outside incidence at the boundary must
fail to contain the component link. Otherwise a crucial witness can be
repaired by a reduced component solution. This also permits unmarked
interior variables and unmarked boundary variables with the inclusion. -/
theorem crucial_nonuniform_crossing [Fintype V] [Fintype A] {net : J → Table V A} {D E : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} (H : RectangularIncidences net D w) (root : J)
    (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v))
    (inj : ∀ r ∈ incidenceComponent H root, Function.Injective (net r).scope)
    (dir : SolutionsSubdirect (fun r : incidenceComponent H root => net r.val) D)
    (le : E ⊆ D) (min : MinimalNonlinearReduction w E) (cr : CrucialIn net D E w)
    (sat : ∃ s, NetworkSolution (fun r : incidenceComponent H root => net r.val) E s)
    (r₀ : incidenceComponent H root) (c : Fin (net r₀.val).arity)
    (extra : let v := (net r₀.val).scope c
      ∃ a b : DomainAt D v, ConnectedValues (fun r : incidenceComponent H root => net r.val) D (v,a.val) (v,b.val) ∧
        ¬ (H.con r₀.val v).r a b) :
    ∃ v, BoundaryVariable net (incidenceComponent H root) v ∧
      ∃ r ∉ incidenceComponent H root, (net r).mentions v ∧ ∃ a b : DomainAt D v,
        ConnectedValues (fun r : incidenceComponent H root => net r.val) D (v,a.val) (v,b.val) ∧ ¬ (H.con r v).r a b := by
  classical
  let Ω := incidenceComponent H root
  let sub := fun r : Ω => net r.val
  let cc := subdirect_cycle_consistent dir
  let z := (net r₀.val).scope c
  have zo : Occurs sub z := ⟨r₀,c,rfl⟩
  obtain ⟨x,hx,rest,_,cover⟩ := cr.2 r₀.val
  have onto (b : DomainAt D z) : ∃ t ∈ (net r₀.val).typedRows D, t c = b := by
    obtain ⟨t,ht,e⟩ := cc.1 _ b.property r₀ c rfl
    exact ⟨fun j => ⟨t j,ht.2.1 j⟩,ht.1,Subtype.ext e⟩
  obtain ⟨t,ht,link,other⟩ := H.shadow_one_coordinate r₀.val c (cl r₀.val) onto
    (σ := valueCongruence (fun r : Ω => cl r.val) cc z) extra cover
  let L := linkedComponents sub D
  let point (v) (a : DomainAt D v) : {p // p ∈ D} := ⟨(v,a.val),a.property⟩
  have agree (j) : L.r (point _ (x ((net r₀.val).scope j))) (point _ (t j)) := by
    by_cases e : j = c
    · subst j; exact link
    · have eqn : x ((net r₀.val).scope j) = t j := other j e
      rw [eqn]
  have path (r : Ω) (i j : Fin (sub r).arity) :
      ConnectedValues sub D ((sub r).scope i,x.values ((sub r).scope i)) ((sub r).scope j,x.values ((sub r).scope j)) := by
    by_cases e : r = r₀
    · subst r
      exact L.trans (agree i) (L.trans (connected_of_pairImage (net := sub) r₀ (inj _ r₀.property) i j
        ⟨t,ht,rfl,rfl⟩) (L.symm (agree j)))
    · exact connected_of_pairImage (net := sub) r (inj _ r.property) i j
        ⟨(net r.val).view x,rest r.val (fun h => e (Subtype.ext h)),rfl,rfl⟩
  have sd := minimal_nonlinear_solutions_subdirect (fun r : Ω => cl r.val) hw dir le min sat
  obtain ⟨y,hy,atZ⟩ := sd z _ (hx z)
  have hyD : NetworkSolution sub D y := ⟨fun v => le (hy.1 v),hy.2⟩
  let yD : DomainAssignment D := fun v => ⟨y v,hyD.1 v⟩
  let both (v : V) := if Occurs sub v then yD v else x v
  by_contra none
  apply cr.1
  refine ⟨DomainAssignment.values both,fun v => ?_,fun r => ?_⟩
  · by_cases h : Occurs sub v
    · simpa [DomainAssignment.values,both,h,yD] using hy.1 v
    · simpa [DomainAssignment.values,both,h] using hx v
  · by_cases inside : r ∈ Ω
    · have eqn : (net r).view both = (net r).view yD := funext fun j =>
        ite_eq_left (show Occurs sub ((net r).scope j) from ⟨⟨r,inside⟩,j,rfl⟩)
      exact (congrArg (fun a => a ∈ (net r).typedRows D) eqn).mpr (hy.2 ⟨r,inside⟩)
    · apply H.saturated r (x := (net r).view x) (y := (net r).view both) (rest r (fun e => inside (e.symm ▸ r₀.property)))
      intro j; let v := (net r).scope j
      change (H.con r v).r (both v) (x v)
      by_cases yes : Occurs sub v
      · rw [show both v = yD v from ite_eq_left yes]
        obtain ⟨p⟩ := walk_of_not_fragmented (incidenceComponent_not_fragmented H root) zo yes
        have py : L.r (point z (yD z)) (point v (yD v)) := ⟨p,p.solution_connects hyD⟩
        have px : L.r (point z (x z)) (point v (x v)) := connected_along_scope_walk x path p
        have same : yD z = x z := Subtype.ext atZ
        rw [same] at py
        have cross : ConnectedValues sub D (v,(yD v).val) (v,(x v).val) :=
          show L.r (point v (yD v)) (point v (x v)) from L.trans (L.symm py) px
        obtain ⟨k,i,ei⟩ := yes
        exact Classical.byContradiction (fun miss => none ⟨v,⟨⟨k.val,k.property,i,ei⟩,r,inside,j,rfl⟩,
          r,inside,⟨j,rfl⟩,yD v,x v,cross,miss⟩)
      · rw [show both v = x v from ite_eq_right yes]

end ZhukCSP
