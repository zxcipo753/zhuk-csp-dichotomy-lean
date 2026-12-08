import ZhukCSP.DividingRowDescent
import ZhukCSP.RetainedPrimeIncidence

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype A] {D : Domains V A} {net : J → Table V A} {w : ∀ v, Op (DomainAt D v) (m+2)}

omit [Fintype A] in
theorem split_rectangle_of_cut {q : Table V A} (i : Fin q.arity)
    (rect : cornerExtension {i} (q.typedRows D) = q.typedRows D) : RectangularAt (q.splitRow D i) := by
  classical
  intro a b x y ax bx by'
  have splice (u v : DomainAt D (q.scope i)) (s t : q.Tail D i) :
      spliceTuple {i} (q.fill i u s) (q.fill i v t) = q.fill i u t := by
    funext j; by_cases e : j=i
    · subst j; simp [spliceTuple,Table.fill]
    · simp [spliceTuple,Table.fill,e]
  change q.fill i a y ∈ q.typedRows D
  rw [← rect]
  exact ⟨q.fill i b x,(splice a b y x).symm ▸ ax,bx,(splice b a x y).symm ▸ by'⟩

/-- All rectangular incidences of a normalized crucial network are
irreducible on essential columns, even for a non-product cruciality test. -/
theorem canonical_crucial_incidences (cl : ∀ r, (net r).CompatibleOn D w)
    (one : OneConsistent net D) (norm : ∀ r, Function.Injective (net r).scope)
    (ess : ∀ r i, (net r).essentialColumn D i) {box : Set (DomainAssignment D)}
    (cr : CrucialRows net D w box) (cut : ∀ r i, cornerExtension {i} ((net r).typedRows D) = (net r).typedRows D) :
    ∃ H : RectangularIncidences net D w, ∀ r i, IrreducibleCongruence (H.con r ((net r).scope i)) := by
  let H := RectangularIncidences.ofTables one cl norm (fun r i => split_rectangle_of_cut i (cut r i))
  refine ⟨H,fun r i => ?_⟩
  let q := net r
  let θ := rectangularCongruence (q.compatible_splitRow i (cl r)) (splitRow_left_total one r i) (H.rect r i)
  have same : H.con r (q.scope i) = θ := congruence_ext_rel (H.shared r i)
  rw [same]
  obtain ⟨z,hz,absent⟩ := row_witness_of_crucial cr r
  obtain ⟨x,rx,y,miss,off⟩ := ess r i
  have proper : ¬ Shared (q.splitRow D i) (y i) (x i) := by
    rintro ⟨t,yt,xt⟩
    have tail : (fun j : {j // j ≠ i} => y j.val) = (fun j : {j // j ≠ i} => x j.val) :=
      funext (fun j => (off _ j.property).symm)
    apply miss; apply (q.split_local i y).mp; rw [tail]
    exact H.rect r i yt xt ((q.split_local i x).mpr rx)
  exact critical_rectangular_irreducible _ _ _ ⟨_,_,proper⟩
    ⟨z i,fun j => z j.val,fun h => absent ((q.split_local i z).mp h),fun _ sc le strict => cover_implies_split i hz sc le strict⟩

end ZhukCSP.Simplified

namespace ZhukCSP.ExpandedCover

variable {V W J K A : Type} {S : StrategyStage V A m} {net : J → Table V A} {child : K → Table W A} {E : Domains W A}
    {F : ExpandedCover net S.domains child E} {k : K} (o : F.Origin k) [∀ v, Nonempty (DomainAt S.domains v)]

theorem Origin.copy_rectangle (inj : Function.Injective o.columns) (same : o.pulledRows = (net o.index).typedRows S.domains)
    (i : Fin (child k).arity) (rect : RectangularAt ((net o.index).splitRow S.domains (o.columns i))) :
    RectangularAt ((child k).splitRow E i) := by
  intro a b x y ax bx by'
  obtain ⟨x,rfl⟩ := o.tailProjection_onto inj i x
  obtain ⟨y,rfl⟩ := o.tailProjection_onto inj i y
  exact (o.split_iff inj same i _ _).mp (rect ((o.split_iff inj same i _ _).mpr ax)
    ((o.split_iff inj same i _ _).mpr bx) ((o.split_iff inj same i _ _).mpr by'))

end ZhukCSP.ExpandedCover
