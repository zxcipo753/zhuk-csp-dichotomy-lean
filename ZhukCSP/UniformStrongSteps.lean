import ZhukCSP.BinaryPropagation
import ZhukCSP.InducedDomains
import ZhukCSP.PCStrongIntersection

namespace ZhukCSP

/-- A binary step uses the same term at all variables. A central step
allows different witnesses for the centers. Both apply before a PC step. -/
inductive StrongStep [Finite A] {D : Domains V A} (w : ∀ v, Op (DomainAt D v) m)
    (C : ∀ v, Set (DomainAt D v)) : Prop
  | binary (t : Term (oneOpSig m) (Fin 2)) (blocks : ∀ v, BinaryBlock (singleAlg (w v)) t (C v) Set.univ)
  | central (centers : ∀ v, IsCentral (w v) (C v))

theorem StrongStep.at_domain [Finite A] {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    {C : ∀ v, Set (DomainAt D v)} (step : StrongStep w C) (v : V) : AbsorberOrCenter (w v) (C v) := by
  cases step with
  | central h => exact Or.inr (h v)
  | binary t h => exact Or.inl ⟨by decide,(h v).subset,(h v).closed,(h v).ambient,t,(h v).absorbs⟩

theorem binary_term_box {I : Type} {A : I → Type} {N : ∀ i, Alg S (A i)} {M : Alg S X}
    {C : ∀ i, Set (A i)} {f : ∀ i, X → A i} (hom : ∀ i, AlgHom M (N i) (f i))
    {t : Term S (Fin 2)} (h : ∀ i, BinaryBlock (N i) t (C i) Set.univ)
    (ne : ∃ x, ∀ i, f i x ∈ C i) : BinaryBlock M t {x | ∀ i, f i x ∈ C i} Set.univ := by
  refine ⟨ne,Set.subset_univ _,?_,fun _ _ _ => trivial,?_⟩
  · intro s x good i
    rw [hom i]; exact (h i).closed s _ (fun j => good j i)
  · intro x j _ good i
    rw [hom_term (hom i)]
    exact (h i).absorbs _ j (fun _ => trivial) (fun k e => good k e i)

theorem binary_term_image {M : Alg S X} {N : Alg S A} {f : X → A} (hom : AlgHom M N f)
    (onto : Function.Surjective f) {t : Term S (Fin 2)} {U : Set X} (h : BinaryBlock M t U Set.univ) :
    BinaryBlock N t (f '' U) Set.univ := by
  classical
  refine ⟨h.inhabited.image f,Set.subset_univ _,?_,fun _ _ _ => trivial,?_⟩
  · intro s x inside
    choose y hy e using inside
    exact ⟨M.op s y,h.closed s _ hy,(hom s y).trans (congrArg (N.op s) (funext e))⟩
  · intro x j _ good
    have lifts (k) : ∃ y, f y = x k ∧ (k ≠ j → y ∈ U) := by
      by_cases e : k = j
      · obtain ⟨y,hy⟩ := onto (x k); exact ⟨y,hy,fun h => (h e).elim⟩
      · obtain ⟨y,hy,fits⟩ := good k e; exact ⟨y,fits,fun _ => hy⟩
    choose y eqn inside using lifts
    exact ⟨_,h.absorbs y j (fun _ => trivial) inside,(hom_term hom t y).trans (congrArg (t.eval N) (funext eqn))⟩

theorem SupportTree.strong_box [Fintype A] [DecidableEq V] [DecidableEq A]
    {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (one : OneConsistent net D) (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v))
    {C : ∀ v, Set (DomainAt D v)} (step : StrongStep w C) {v} (t : SupportTree net v) (hit : (t.box C).Nonempty) :
    AbsorberOrCenter (subOp (t.relation_closed cl)) (t.box C) := by
  classical
  let := Fintype.ofFinite t.Pos
  cases step with
  | binary term h =>
    have block := binary_term_box (fun p => t.coord_hom cl p rfl) (fun p => h (t.label p)) hit
    exact Or.inl ⟨by decide,block.subset,block.closed,block.ambient,term,block.absorbs⟩
  | central h =>
    have special := t.realization_special cl hw
    exact Or.inr (central_finite_inter special (C := fun p => (coord p rfl) ⁻¹' C (t.label p))
      (fun p => central_preimage special (t.coord_hom cl p rfl) (t.coord_onto one p rfl) (h (t.label p))) hit)

end ZhukCSP
