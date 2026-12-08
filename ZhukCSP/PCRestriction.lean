import ZhukCSP.SafeReduction
import ZhukCSP.PCRectangles

namespace ZhukCSP

def Realizes (net : J → Table V A) (D : Domains V A) (u v : V) (e : A ≃ A) :=
  ∃ p : Walk net u v, ∀ a b, p.Connects D a b → e a = b

def Rigid (net : J → Table V A) (D : Domains V A) (u v : V) (e : A ≃ A) :=
  Realizes net D u v e ∧ Realizes net D v u e.symm

private theorem realizes_comp {net : J → Table V A} {D : Domains V A}
    {e f : A ≃ A} (p : Realizes net D u v e) (q : Realizes net D v z f) :
    Realizes net D u z (e.trans f) := by
  obtain ⟨p,hp⟩ := p; obtain ⟨q,hq⟩ := q
  refine ⟨p.append q,fun a b h => ?_⟩
  obtain ⟨c,h1,h2⟩ := (Walk.connects_append ..).mp h
  exact (congrArg f (hp _ _ h1)).trans (hq _ _ h2)

private theorem rigid_comp {net : J → Table V A} {D : Domains V A}
    {e f : A ≃ A} (p : Rigid net D u v e) (q : Rigid net D v z f) : Rigid net D u z (e.trans f) :=
  ⟨realizes_comp p.1 q.1,realizes_comp q.2 p.2⟩

theorem rigid_agree {net : J → Table V A} {D : Domains V A} (cc : CycleConsistent net D)
    {u v : V} {a : A} (ha : (u,a) ∈ D) {e f : A ≃ A}
    (p : Rigid net D u v e) (q : Rigid net D u v f) : e a = f a := by
  obtain ⟨⟨p,hp⟩,_⟩ := p; obtain ⟨_,⟨q,hq⟩⟩ := q
  obtain ⟨b,h1,h2⟩ := (Walk.connects_append ..).mp (cc.2 u a ha (p.append q))
  exact (hp a b h1).trans ((f.apply_symm_apply b).symm.trans (congrArg f (hq b a h2)))

private theorem rigid_edge {net : J → Table V A} {D : Domains V A} (r : J) (i j : Fin (net r).arity)
    (e : A ≃ A) (h : ∀ t, (net r).Valid D t → e (t i) = t j) :
    Rigid net D ((net r).scope i) ((net r).scope j) e := by
  constructor
  · refine ⟨.step r i j (.nil _),?_⟩
    rintro _ _ ⟨t,ht,⟨rfl,_⟩,rfl⟩; exact h _ ht
  · refine ⟨.step r j i (.nil _),?_⟩
    rintro _ _ ⟨t,ht,⟨rfl,_⟩,rfl⟩; exact e.symm_apply_eq.mpr (h _ ht).symm

/-- In a cycle-consistent permutation network, any old solution can be repinned
on a connected component of functional constraints. Each unconstrained pair of
columns is free. Domains may differ when the edge bijections extend to the carrier. -/
theorem permutation_repin {net : J → Table V A} {D : Domains V A}
    (cc : CycleConsistent net D)
    (assemble : ∀ r (x : Tuple A (net r).arity),
      (∀ i, ((net r).scope i,x i) ∈ D) →
      (∀ i j (e : A ≃ A), (∀ t, (net r).Valid D t → e (t i) = t j) → e (x i) = x j) →
      x ∈ (net r).rows)
    {s : V → A} (sol : NetworkSolution net D s) (root : V) (a : A) (ha : (root,a) ∈ D) :
    ∃ t, NetworkSolution net D t ∧ t root = a := by
  classical
  let reach (v : V) := ∃ e, Rigid net D root v e
  let t (v : V) := if h : reach v then h.choose a else s v
  have val {v e} (he : Rigid net D root v e) : t v = e a := by
    have hv : reach v := ⟨e,he⟩
    rw [show t v = hv.choose a from dite_eq_left hv]
    exact rigid_agree cc ha hv.choose_spec he
  have dn : InDomain t D := by
    intro v; by_cases h : reach v
    · obtain ⟨e,he⟩ := h; rw [val he]
      obtain ⟨⟨p,hp⟩,⟨q,_⟩⟩ := he
      obtain ⟨b,hb,_⟩ := (Walk.connects_append ..).mp (cc.2 root a ha (p.append q))
      rw [hp a b hb]; exact Walk.end_mem hb
    · rw [show t v = s v from dite_eq_right h]; exact sol.1 _
  have ident : Realizes net D root root (Equiv.refl A) := ⟨.nil _,fun _ _ h => h.1⟩
  refine ⟨t,⟨dn,fun r => assemble r _ (fun _ => dn _) ?_⟩,val (e := Equiv.refl A) ⟨ident,ident⟩⟩
  intro i j e h
  have edge := rigid_edge r i j e h
  change e (t _) = t _
  by_cases hi : reach ((net r).scope i)
  · obtain ⟨f,hf⟩ := hi; rw [val hf,val (rigid_comp hf edge)]; rfl
  · have hj : ¬ reach ((net r).scope j) := fun ⟨f,hf⟩ => hi ⟨_,rigid_comp hf (e := f) (f := e.symm) ⟨edge.2,edge.1⟩⟩
    rw [show t ((net r).scope i) = _ from dite_eq_right hi,show t ((net r).scope j) = _ from dite_eq_right hj]
    exact h _ ⟨sol.2 r,fun _ => sol.1 _,fun _ _ he => congrArg s he⟩

/-- A PC-only case of safe restriction. All variables have the indicated full
finite carrier. Operations may vary across variables, and each table is a
compatible subdirect relation on its columns by cycle consistency. -/
theorem pc_safe_restriction [Fintype A] [Nonempty A] {net : J → Table V A} {D : Domains V A}
    (dom : ∀ v a, (v,a) ∈ D) (w : V → Op A m) (hw : ∀ v, SpecialWNU (w v))
    (cf : ∀ v, CenterFree (w v)) (bf : ∀ v, BinaryFree (singleAlg (w v)))
    (pc : ∀ v, PolynomiallyComplete (singleAlg (w v))) (cc : CycleConsistent net D)
    (closed : ∀ r, IsSubuniverse (singleAlg (piOp (fun i => w ((net r).scope i)))) {t | (net r).Valid D t})
    (root : V) (C : Set A) (hn : C.Nonempty) :
    (∃ s, NetworkSolution net (restrictDomains D (fun u => {a | u = root → a ∈ C})) s) ↔
      ∃ s, NetworkSolution net D s := by
  classical
  constructor
  · rintro ⟨s,h⟩; exact ⟨s,((restrict_solution_iff _ _).mp h).1⟩
  · rintro ⟨s,hs⟩; obtain ⟨a,ha⟩ := hn
    apply Exists.imp (fun t (h : NetworkSolution net D t ∧ t root = a) =>
      (restrict_solution_iff _ _).mpr ⟨h.1,by intro v hv; subst v; rwa [h.2]⟩)
    apply permutation_repin cc _ hs root a (dom _ _)
    intro r x _ force
    let R : Set (Tuple A (net r).arity) := {t | (net r).Valid D t}
    have ne : R.Nonempty := ⟨s ∘ (net r).scope,hs.2 r,fun _ => hs.1 _,fun _ _ e => congrArg s e⟩
    have sd (i : Fin (net r).arity) (a : A) : ∃ t ∈ R, t i = a :=
      cc.1 (_,a) (dom _ _) r i rfl
    apply And.left (b := (∀ i, ((net r).scope i,x i) ∈ D) ∧ ∀ i j, (net r).scope i = (net r).scope j → x i = x j)
    apply (pc_subdirect_decomposition (fun _ => hw _) (fun _ => cf _) (fun _ => bf _)
      (fun i _ _ => Or.inl (pc ((net r).scope i))) (closed r) ne sd x).mpr
    intro i j
    let Q (a b : A) := ∃ t ∈ R, t i = a ∧ t j = b
    have comp : Compatible (singleAlg (w ((net r).scope i))) (singleAlg (w ((net r).scope j))) Q := by
      intro op y z h; choose t ht hy hz using h
      exact ⟨_,closed r op t ht,congrArg _ (funext hy),congrArg _ (funext hz)⟩
    have sub : Subdirect Q :=
      ⟨fun c => by obtain ⟨t,ht,h⟩ := sd i c; exact ⟨_,t,ht,h,rfl⟩,
       fun c => by obtain ⟨t,ht,h⟩ := sd j c; exact ⟨_,t,ht,rfl,h⟩⟩
    rcases pc_binary_rectangularity (hw _) (hw _) (cf _) (cf _) (bf _) (bf _) (pc _) (pc _) comp sub with ⟨e,he⟩ | full
    · exact (he _ _).mpr (force i j e (fun t ht => (he _ _).mp ⟨t,ht,rfl,rfl⟩))
    · exact full _ _

end ZhukCSP
