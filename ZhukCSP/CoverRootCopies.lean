import ZhukCSP.TreeCoverAtoms
import ZhukCSP.TaggedCoverRows

namespace ZhukCSP

namespace CoverRow

/-- Move all ports of a covered row to fresh root occurrences, preserving
their parent names and domains. Only copies of the old row ports matter. -/
def relocate {net : J → Table V A} {D : Domains V A} {E : Domains W A} {E' : Domains Z A}
    {f : W → V} {f' : Z → V} {q : Table W A} (old : CoverRow f net D q E)
    (u : W → Z) (names : ∀ w, f' (u w) = f w) (inj : Function.Injective u)
    (dom : ∀ w a, (w,a) ∈ E → (u w,a) ∈ E') : CoverRow f' net D (q.renameOn u) E' := by
  have lift {t} (h : q.Valid E t) : (q.renameOn u).Valid E' t :=
    ⟨h.1,fun i => dom _ _ (h.2.1 i),fun i j e => h.2.2 i j (inj e)⟩
  cases old with
  | weak r cols sc no row =>
    exact .weak r cols (fun i => (names _).trans (sc i))
      (fun i j e => congrArg u (no i j ((names _).symm.trans (e.trans (names _))))) (fun t h => lift (row t h))
  | diagonal v sc row =>
    exact .diagonal v (fun i => (names _).trans (sc i)) (fun a h => lift (row a h))

end CoverRow

namespace Table

/-- The reduced and root-copy tables have identical port carriers and
operations on raw values. This transports the intersection of *all* proper
compatible weakenings in both directions. -/
theorem cover_on_root_copy [Fintype A] (q : Table W A) (u : W → Z)
    {D : Domains W A} {E : Domains Z A} (same : ∀ w a, (u w,a) ∈ E ↔ (w,a) ∈ D)
    {w : ∀ v, Op (DomainAt D v) n} {w' : ∀ v, Op (DomainAt E v) n}
    (op : ∀ v x, (w' (u v) x).val = (w v (fun k => ⟨(x k).val,(same _ _).mp (x k).property⟩)).val)
    (x : DomainAssignment E) :
    ((q.renameOn u).cover w').Satisfied x.values ↔ (q.cover w).Satisfied (x.values ∘ u) := by
  let e : (q.renameOn u).Local E ≃ q.Local D :=
    ⟨fun a i => ⟨(a i).val,(same _ _).mp (a i).property⟩,
      fun b i => ⟨(b i).val,(same _ _).mpr (b i).property⟩,fun _ => rfl,fun _ => rfl⟩
  let M := singleAlg (piOp fun i => w' ((q.renameOn u).scope i))
  let N := singleAlg (piOp fun i => w (q.scope i))
  have hom : AlgHom M N e := fun _ a => funext fun i => Subtype.ext (op _ _)
  have back : AlgHom N M e.symm := fun j a => e.injective ((hom j (e.symm ∘ a)).symm)
  let y : DomainAssignment D := fun v => ⟨(x (u v)).val,(same _ _).mp (x (u v)).property⟩
  change (fun i => ((q.renameOn u).view x i).val) ∈ ((q.renameOn u).cover w').rows ↔
    (fun i => (q.view y i).val) ∈ (q.cover w).rows
  change (fun i => ((q.renameOn u).view x i).val) ∈ ((q.renameOn u).onScope (relationCover M ((q.renameOn u).typedRows E))).rows ↔
    (fun i => (q.view y i).val) ∈ (q.onScope (relationCover N (q.typedRows D))).rows
  rw [(q.renameOn u).mem_onScope _ _,q.mem_onScope _ _]
  constructor
  · intro h U cl lt
    apply h (e ⁻¹' U) (fun s a ha => (congrArg (· ∈ U) (hom s a)).mpr (cl s (e ∘ a) ha))
    exact lt_of_le_of_ne (fun a ha => lt.le (show e a ∈ q.typedRows D from ha)) (fun eqn => lt.ne (Set.ext fun a =>
      Set.ext_iff.mp eqn (e.symm a)))
  · intro h U cl lt
    apply h (e.symm ⁻¹' U) (fun s a ha => (congrArg (· ∈ U) (back s a)).mpr (cl s (e.symm ∘ a) ha))
    exact lt_of_le_of_ne (fun a ha => lt.le (show e.symm a ∈ (q.renameOn u).typedRows E from ha)) (fun eqn => lt.ne (Set.ext fun a =>
      Set.ext_iff.mp eqn (e a)))

end Table
end ZhukCSP
