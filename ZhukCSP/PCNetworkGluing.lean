import ZhukCSP.PathRowCoverage

namespace ZhukCSP.StrategyStage.NetworkFormulas

variable {W J V A : Type} [Fintype W] [Fintype J] [Fintype A]
    {S : StrategyStage V A m} {net : J → Table W A} {f : W → V} (P : NetworkFormulas S net f)

/-- Before the incidence equalities are imposed each row has its own
private positions. The visible variables are independent in this formula. -/
def separateRows : OccurrenceFormula S :=
  { P.allRows with
    rows := {x | ∀ r, (fun i => x (.inr ⟨r,i⟩)) ∈ (P.body r).rows}
    closed := fun s x h r => (P.body r).closed s (fun k i => x k (.inr ⟨r,i⟩)) (fun k => h k r) }

omit [Fintype A] in
theorem separate_covered (rows : ∀ r, (P.body r).Covered)
    {s} (seed : P.allRows.Holds S.domains s) : P.separateRows.Covered := by
  classical
  intro i a h
  cases i with
  | inl v =>
    let g := Function.update (fun w => s (.inl w)) v a
    refine ⟨Sum.elim g (fun k => s (.inr k)),⟨fun r => (seed.1 r).1,Sum.rec (fun w => ?_)
      (fun k => seed.2 (.inr k))⟩,by change g v = a; simp [g]⟩
    by_cases e : w = v
    · subst w; simpa [g] using h
    · change (f w,g w) ∈ S.domains
      rw [show g w = s (.inl w) from Function.update_of_ne e ..]; exact seed.2 (.inl w)
  | inr k =>
    obtain ⟨r,i⟩ := k
    obtain ⟨z,hz,ez⟩ := rows r i a h
    let old (r : J) (i : (P.body r).Pos) := s (.inr ⟨r,i⟩)
    let g := Function.update old r z
    have ok (k) : (P.body k).Holds S.domains (g k) := by
      by_cases e : k = r
      · subst k; simpa [g] using hz
      · rw [show g k = old k from Function.update_of_ne e ..]
        exact ⟨(seed.1 k).1,fun i => seed.2 (.inr ⟨k,i⟩)⟩
    exact ⟨Sum.elim (fun w => s (.inl w)) (fun p => g p.1 p.2),
      ⟨fun k => (ok k).1,Sum.rec (fun w => seed.2 (.inl w)) (fun z => (ok z.1).2 z.2)⟩,
      by change g r i = a; simpa [g] using ez⟩

/-- Glue each table column to its visible variable. Lemma 7.19 is
applied once per identification. Only visible old values need to extend
to solutions of the entire formula. -/
theorem pc_allRows {E} (red : MinimalDomainStep S E) (kind : red.kind = .pc)
    (rows : ∀ r, (P.body r).Covered)
    (shared : ∀ v a, (f v,a) ∈ S.domains → ∃ x, P.allRows.Holds S.domains x ∧ x (.inl v) = a)
    {s} (seed : P.allRows.Holds E s) : P.allRows.BoxPC E := by
  classical
  let X := P.separateRows
  let Y := P.allRows
  let embed (y : Y.witnesses) : X.witnesses := ⟨y.val,fun k => (y.property k).1⟩
  have openSeed : X.Holds E s := ⟨fun k => (seed.1 k).1,seed.2⟩
  have c := P.separate_covered rows (s := s) ⟨seed.1,fun i => red.subset (seed.2 i)⟩
  let I := (k : J) × Fin (net k).arity
  let v (i : I) := f ((net i.1).scope i.2)
  let l (i : I) := X.coord (.inl ((net i.1).scope i.2)) (v := v i) rfl
  let r (i : I) := X.coord (.inr ⟨i.1,P.port i.1 i.2⟩) (v := v i) (P.sort _ _)
  let : Nonempty Y.witnesses := ⟨Y.witness red.subset seed⟩
  have all (i : I) (b : DomainAt S.domains (v i)) : ∃ x, (∀ j, l j x = r j x) ∧ l i x = b := by
    obtain ⟨x,hx,e⟩ := shared _ _ b.property
    let z := Y.witness (fun _ h => h) hx
    exact ⟨embed z,fun j => Subtype.ext ((hx.1 j.1).2 j.2).symm,Subtype.ext e⟩
  apply pc_trace_after_joins (I := I) X.witnesses.special (fun i => (S.special (v i)).1.2.1)
    (f := embed) (w := Y.witnesses.op) (fun _ _ => rfl) (l := l) (r := r)
    (fun i => X.coord_hom' (.inl ((net i.1).scope i.2)) rfl)
    (fun i => X.coord_hom' (.inr ⟨i.1,P.port i.1 i.2⟩) (P.sort _ _)) all _ (c.box_pc red kind openSeed)
  intro x h
  exact ⟨⟨x.val,fun k => ⟨x.property k,fun i => (congrArg Subtype.val (h ⟨k,i⟩)).symm⟩⟩,rfl⟩

end ZhukCSP.StrategyStage.NetworkFormulas
