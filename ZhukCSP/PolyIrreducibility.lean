import ZhukCSP.PolyProjection

namespace ZhukCSP.PolyIrreducibility

open Search PolyProjection

/-- A connected nonlinked projection has every active variable in the test
at every active root. A missing variable would join all values at one
vertex, and path lifting would join all values throughout the projection. -/
theorem active_kept {qs : Input n d} {D : State n d} {child : L → Table W (Fin d)}
    {E : Domains W (Fin d)} (f : W ↪ Fin n)
    (dom : ∀ u a, (u,a) ∈ E ↔ (f u,a) ∈ D)
    (rows : ∀ l, ∃ (r : Fin qs.length) (c : Fin (child l).arity → Fin (qs.get r).arity),
      (∀ i, f ((child l).scope i) = (qs.get r).scope (c i)) ∧
      ∀ t, (child l).Valid E t ↔ ∃ z, (qs.get r).Valid D z ∧ t = z ∘ c)
    (one : OneConsistent (listNetwork qs) D) (nf : ¬ Fragmented child)
    (nl : ¬ InstanceLinked child E) {u v} (ou : Occurs child u) (ov : Occurs child v) :
    keep (pairs qs D) D (f u) (f v) = true := by
  classical
  have oc : OneConsistent child E := by
    rintro ⟨x,b⟩ hb l i ei
    obtain ⟨r,c,h,hc⟩ := rows l
    obtain ⟨z,hz,e⟩ := one (f x,b) ((dom _ _).mp hb) r (c i) ((h i).symm.trans (congrArg f ei))
    exact ⟨z ∘ c,(hc _).mpr ⟨z,hz,rfl⟩,e⟩
  apply decide_eq_true; right; intro a _
  by_contra! full
  have path := (walk_of_not_fragmented nf ou ov).some
  have reach (b) (hb : (v,b) ∈ E) : ConnectedValues child E (u,a) (v,b) :=
    ⟨path,projected_connects (net := listNetwork qs) f rows path (full b ((dom _ _).mp hb)) dom⟩
  apply nl; intro t ot x y hx hy
  let p := (walk_of_not_fragmented nf ot ov).some
  obtain ⟨b,hb⟩ := p.supports_forward oc hx
  obtain ⟨c,hc⟩ := p.supports_forward oc hy
  obtain ⟨s,hs⟩ := reach b (Walk.end_mem hb)
  obtain ⟨z,hz⟩ := reach c (Walk.end_mem hc)
  exact connectedValues_trans (a := (t,x)) (b := (v,b)) ⟨p,hb⟩
    (connectedValues_trans (b := (u,a)) ⟨s.reverse,s.connects_reverse hs⟩
      (connectedValues_trans (b := (v,c)) ⟨z,hz⟩ ⟨p.reverse,p.connects_reverse hc⟩))

def query (qs : Input n d) (D : State n d) (u : Fin n) :=
  qs.map (fun q => project q D (keep (pairs qs D) D u))

def Passed (qs : Input n d) (D : State n d) :=
  ∀ u a, (u,a) ∈ D → Sat (query qs D u) (queryDom (pairs qs D) D u a)

theorem passed_irreducible (qs : Input n d) (D : State n d)
    (one : OneConsistent (listNetwork qs) D) (live : ∀ v, ∃ a, (v,a) ∈ D)
    (ok : Passed qs D) : Irreducible (listNetwork qs) D := by
  classical
  rintro W L _ _ child E ⟨f,dom,rows⟩
  by_cases nf : Fragmented child
  · exact Or.inl nf
  by_cases nl : InstanceLinked child E
  · exact Or.inr (Or.inl nl)
  right; right
  choose defaultValue hdefault using live
  have through (u : W) (ou : Occurs child u) (a) (ha : (u,a) ∈ E) :
      ∃ s, NetworkSolution child E s ∧ s u = a := by
    let R := pairs qs D
    let K := keep R D (f u)
    have active v (h : Occurs child v) : K (f v) = true := active_kept f dom rows one nf nl ou h
    obtain ⟨y,yd,ys⟩ := ok _ _ ((dom _ _).mp ha)
    let s v := if Occurs child v then y (f v) else defaultValue (f v)
    have pair v (ov : Occurs child v) : ((f u,a),(f v,y (f v))) ∈ R := by
      have e := (Finset.mem_filter.mp (yd (f v))).2
      change (if K (f v) then _ else _) at e
      rwa [ite_eq_left (active v ov)] at e
    have seed := (pairClose_spec (pairSeed (listNetwork qs) D)).2.1
    refine ⟨s,⟨fun v => (dom _ _).mpr ?_,fun l => ?_⟩,?_⟩
    · by_cases h : Occurs child v
      · rw [show s v = y (f v) from ite_eq_left h]
        exact (Finset.mem_product.mp (Finset.mem_filter.mp (seed (pair v h))).1).2
      · rw [show s v = defaultValue (f v) from ite_eq_right h]; exact hdefault _
    · obtain ⟨r,c,scope,eqn⟩ := rows l
      have mem : project (qs.get r) D K ∈ query qs D (f u) :=
        List.mem_map.mpr ⟨qs.get r,qs.get_mem r,rfl⟩
      obtain ⟨j,ej⟩ := List.mem_iff_get.mp mem
      have hy : (project (qs.get r) D K).Satisfied y := ej ▸ ys j
      obtain ⟨z,hz,h⟩ := (project_spec ..).mp hy
      apply ((eqn _).mpr ⟨z,hz,?_⟩).1
      funext i
      have occurs : Occurs child ((child l).scope i) := ⟨l,i,rfl⟩
      change s _ = z (c i)
      rw [show s ((child l).scope i) = y (f ((child l).scope i)) from ite_eq_left occurs,scope i]
      exact (h _ ((scope i) ▸ active _ occurs)).symm
    · rw [show s u = y (f u) from ite_eq_left ou]
      exact ((Finset.mem_filter.mp (seed (pair u ou))).2.1 rfl).symm
  intro v a ha
  by_cases h : Occurs child v
  · exact through v h a ha
  unfold InstanceLinked at nl
  push Not at nl
  obtain ⟨u,ou,b,_,hb,_,_⟩ := nl
  obtain ⟨s,hs,_⟩ := through u ou b hb
  refine ⟨Function.update s v a,⟨fun t => ?_,fun r => ?_⟩,Function.update_self ..⟩
  · by_cases e : t = v
    · subst t; simpa using ha
    · simpa [Function.update_of_ne e] using hs.1 t
  · have eqn : Function.update s v a ∘ (child r).scope = s ∘ (child r).scope :=
      funext fun i => Function.update_of_ne (fun e => h ⟨r,i,e⟩) ..
    exact (congrArg (fun t => t ∈ (child r).rows) eqn).mpr (hs.2 r)

end ZhukCSP.PolyIrreducibility
