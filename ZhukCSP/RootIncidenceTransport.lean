import ZhukCSP.LocalTreeHistories
import ZhukCSP.CoverRootCopies
import ZhukCSP.DividingTypeIsomorphisms

namespace ZhukCSP.Simplified

theorem fill_root_value {Z A : Type} (r : Table Z A) {D : Domains Z A} (i : Fin r.arity)
    (a : DomainAt D (r.scope i)) (b : r.Tail D i) : (r.fill i a b i).val = a.val := by simp [Table.fill]

theorem fill_tail_value {Z A : Type} (r : Table Z A) {D : Domains Z A} (i : Fin r.arity)
    (a : DomainAt D (r.scope i)) (b : r.Tail D i) {j : Fin r.arity} (ne : j ≠ i) :
    (r.fill i a b j).val = (b ⟨j,ne⟩).val := by simp [Table.fill,ne]

/-- Transport the head and all the tail coordinates of a root copy together.
This preserves rectangle completion, the incidence kernel and both possible
linear certificates used in the two structural alternatives of 42. -/
theorem root_incidence_transport {V W A : Type} [Fintype A] {D : Domains V A} {E : Domains W A}
    {w : ∀ v, Op (DomainAt D v) (m+2)} {w' : ∀ v, Op (DomainAt E v) (m+2)}
    (hw : ∀ v, SpecialWNU (w v)) (hw' : ∀ v, SpecialWNU (w' v))
    (u : V → W) (same : ∀ v a, (u v,a) ∈ E ↔ (v,a) ∈ D)
    (op : ∀ v x, (w' (u v) x).val = (w v (fun k => ⟨(x k).val,(same _ _).mp (x k).property⟩)).val)
    (q : Table V A) (i : Fin q.arity) (cl : q.CompatibleOn D w) (cl' : (q.renameOn u).CompatibleOn E w')
    (onto : ∀ a, ∃ b, q.splitRow D i a b) (onto' : ∀ a, ∃ b, (q.renameOn u).splitRow E i a b)
    (rect : RectangularAt (q.splitRow D i)) :
    ∃ rect' : RectangularAt ((q.renameOn u).splitRow E i),
      let σ := rectangularCongruence (q.compatible_splitRow i cl) onto rect
      let θ := rectangularCongruence ((q.renameOn u).compatible_splitRow i cl') onto' rect'
      (LinearEquality (factorOfCongruence (domainAlg hw _) σ).target →
        LinearEquality (factorOfCongruence (domainAlg hw' _) θ).target) ∧
      (IrreducibleCongruence σ → IrreducibleCongruence θ) ∧
      ∀ p, PrimeBridgeLabel σ p → Nonempty (PrimeBridgeLabel θ p) := by
  let e (v) : DomainAt E (u v) ≃ DomainAt D v :=
    ⟨fun a => ⟨a.val,(same _ _).mp a.property⟩,fun a => ⟨a.val,(same _ _).mpr a.property⟩,fun _ => rfl,fun _ => rfl⟩
  let tail : (q.renameOn u).Tail E i ≃ q.Tail D i :=
    ⟨fun t j => e _ (t j),fun t j => (e _).symm (t j),fun _ => rfl,fun _ => rfl⟩
  have split (a b) : (q.renameOn u).splitRow E i a b ↔ q.splitRow D i (e _ a) (tail b) := by
    apply iff_of_eq; apply congrArg (· ∈ q.rows)
    funext j; by_cases eqn : j=i
    · subst j; exact (fill_root_value (q.renameOn u) i a b).trans (fill_root_value q i (e _ a) (tail b)).symm
    · exact (fill_tail_value (q.renameOn u) i a b eqn).trans (fill_tail_value q i (e _ a) (tail b) eqn).symm
  let rect' : RectangularAt ((q.renameOn u).splitRow E i) := by
    intro a b c d ac bc bd
    exact (split a d).mpr (rect ((split _ _).mp ac) ((split _ _).mp bc) ((split _ _).mp bd))
  refine ⟨rect',?_⟩
  intro σ θ
  let X := domainAlg hw' (u (q.scope i))
  let Y := domainAlg hw (q.scope i)
  let f := e (q.scope i)
  have hom : X.Hom Y f := fun _ x => Subtype.ext (op _ _)
  have ker : θ = σ.pull hom := by
    apply congruence_ext_rel
    intro a b
    change (∃ t, (q.renameOn u).splitRow E i a t ∧ (q.renameOn u).splitRow E i b t) ↔
      ∃ t, q.splitRow D i (f a) t ∧ q.splitRow D i (f b) t
    exact ⟨fun ⟨t,at',bt⟩ => ⟨tail t,(split _ _).mp at',(split _ _).mp bt⟩,
      fun ⟨t,at',bt⟩ => ⟨tail.symm t,(split _ _).mpr at',(split _ _).mpr bt⟩⟩
  let G := (factorOfCongruence Y σ).precomp hom f.surjective
  have rel (a b) : (factorOfCongruence X θ).kernel.r a b ↔ G.kernel.r a b := by
    have eθ : θ.r a b ↔ σ.r (f a) (f b) := by rw [ker]; rfl
    exact (factor_kernel_iff θ a b).trans (eθ.trans (factor_kernel_iff (X := Y) σ (f a) (f b)).symm)
  refine ⟨((factorOfCongruence X θ).linear_iff_of_kernel G rel).mpr,fun irr => ker ▸ (irreducible_pull_iff hom f.surjective σ).mpr irr,?_⟩
  intro p L; rw [ker]
  exact ⟨{ rel := fun a b z => L.rel (f a) (f b) z
           closed := fun a b z h => by
             change L.rel (f (X.op a)) (f (X.op b)) _
             rw [show f (X.op a) = Y.op (f ∘ a) from hom () a,show f (X.op b) = Y.op (f ∘ b) from hom () b]
             exact L.closed _ _ _ h
           projection := fun a b => (L.projection _ _).trans (star_pull_iff hom f.surjective σ a b).symm
           detects := fun h => L.detects h }⟩

end ZhukCSP.Simplified
