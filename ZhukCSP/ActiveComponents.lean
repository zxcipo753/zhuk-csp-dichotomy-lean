import ZhukCSP.ComponentStrategies

namespace ZhukCSP

def activePart (net : J → Table V A) (D : Domains V A) (root : V × A) (v : V) : Set A :=
  {b | Occurs net v → b ∈ componentPart net D root v}

variable {net : J → Table V A} {D E : Domains V A} {u : V} {c : A}

theorem active_component_one (le : E ⊆ D) (oc : OneConsistent net E) :
    OneConsistent net (restrictDomains E (activePart net D (u,c))) := by
  classical
  rintro ⟨v,a⟩ h r i eqn
  change (net r).scope i = v at eqn
  subst v
  obtain ⟨ha,atRoot⟩ := Finset.mem_filter.mp h
  obtain ⟨z,hz,ez⟩ := oc _ ha r i rfl
  have old : (net r).Valid D z := ⟨hz.1,fun j => le (hz.2.1 j),hz.2.2⟩
  have start : z i ∈ componentPart net D (u,c) ((net r).scope i) := ez.symm ▸ atRoot ⟨r,i,rfl⟩
  exact ⟨z,⟨hz.1,fun j => Finset.mem_filter.mpr ⟨hz.2.1 j,fun _ => row_in_component old start j⟩,hz.2.2⟩,ez⟩

theorem active_component_live (le : E ⊆ D) (oc : OneConsistent net E) (inh : ∀ v, ∃ a, (v,a) ∈ E)
    (nf : ¬ Fragmented net) (ou : Occurs net u) (hc : (u,c) ∈ E) (v : V) :
    ∃ a, (v,a) ∈ restrictDomains E (activePart net D (u,c)) := by
  classical
  by_cases active : Occurs net v
  · obtain ⟨a,ha⟩ := component_meets_reduction le oc hc (walk_of_not_fragmented nf ou active).some
    obtain ⟨hd,part⟩ := Finset.mem_filter.mp ha
    exact ⟨a,Finset.mem_filter.mpr ⟨hd,fun _ => part⟩⟩
  · obtain ⟨a,ha⟩ := inh v
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,fun h => (active h).elim⟩⟩

theorem active_component_subdirect (sd : SolutionsSubdirect net D) (nf : ¬ Fragmented net)
    (ou : Occurs net u) (hc : (u,c) ∈ D) : SolutionsSubdirect net (restrictDomains D (activePart net D (u,c))) := by
  classical
  intro v a ha
  obtain ⟨hd,part⟩ := Finset.mem_filter.mp ha
  have anchored {p b} (op : Occurs net p) (s : V → A) (hs : NetworkSolution net D s)
      (e : s p = b) (inside : b ∈ componentPart net D (u,c) p) :
      NetworkSolution net (restrictDomains D (activePart net D (u,c))) s := by
    apply (restrict_solution_iff _ _).mpr
    refine ⟨hs,fun y oy => ?_⟩
    let q := (walk_of_not_fragmented nf op oy).some
    exact connectedValues_trans inside ⟨q,e ▸ q.solution_connects hs⟩
  by_cases active : Occurs net v
  · obtain ⟨s,hs,e⟩ := sd v a hd
    exact ⟨s,anchored active s hs e (part active),e⟩
  · obtain ⟨s,hs,e⟩ := sd u c hc
    have h := anchored ou s hs e ⟨.nil u,rfl,hc⟩
    let t := Function.update s v a
    refine ⟨t,⟨fun y => ?_,fun r => ?_⟩,Function.update_self ..⟩
    · by_cases f : y=v
      · subst y; simpa [t] using ha
      · simpa [t,f] using h.1 y
    · have eqn : t ∘ (net r).scope = s ∘ (net r).scope := funext fun i =>
        Function.update_of_ne (fun f => active ⟨r,i,f⟩) ..
      exact (congrArg (fun z => z ∈ (net r).rows) eqn).mpr (h.2 r)

theorem active_component_proper (ou : Occurs net u) {a b : A} (ha : (u,a) ∈ D) (hb : (u,b) ∈ D)
    (apart : ¬ ConnectedValues net D (u,a) (u,b)) (c : A) :
    restrictDomains D (activePart net D (u,c)) ⊂ D := by
  classical
  refine Finset.ssubset_iff_subset_ne.mpr ⟨restrictDomains_subset ..,fun eqn => apart ?_⟩
  have all {y} (h : (u,y) ∈ D) : y ∈ activePart net D (u,c) u :=
    (Finset.mem_filter.mp (show (u,y) ∈ restrictDomains D (activePart net D (u,c)) from eqn.symm ▸ h)).2
  obtain ⟨p,hp⟩ := all ha ou
  have hq : ConnectedValues net D (u,c) (u,b) := all hb ou
  exact connectedValues_trans ⟨p.reverse,p.connects_reverse hp⟩ hq

end ZhukCSP
