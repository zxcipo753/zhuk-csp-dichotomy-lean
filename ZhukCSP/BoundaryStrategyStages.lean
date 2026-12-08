import ZhukCSP.ThreeCopyStrategy
import ZhukCSP.LinearHiddenDomains

namespace ZhukCSP.StrategyStage

variable {P V A : Type} {S T : StrategyStage V A m} {label : P → V} {R : Set (P → A)}

/-- Freeze the private variables at a given stage and project to the chosen
boundary. Later restrictions on the boundary alone act on this fixed relation. -/
def boundaryAt (S : StrategyStage V A m) (R : Set (P → A)) (label : P → V) (O : Set P) :
    Set (O → A) := {a | ∃ x ∈ R, S.Fits label x ∧ ∀ i : O, x i.val = a i}

theorem boundaryAt_subdirect (inc : T.Inside S) (sd : T.SubdirectAt label R) (O : Set P) :
    T.SubdirectAt (fun i : O => label i.val) (S.boundaryAt R label O) := by
  obtain ⟨x,hx,fit⟩ := sd.1
  refine ⟨⟨fun i => x i.val,⟨x,hx,fits_mono label inc fit,fun _ => rfl⟩,fun i => fit i.val⟩,fun i a => ?_⟩
  obtain ⟨y,hy,fy,e⟩ := sd.2 i.val a
  exact ⟨fun j => y j.val,⟨y,hy,fits_mono label inc fy,fun _ => rfl⟩,fun j => fy j.val,e⟩

theorem boundaryAt_closed (inc : T.Inside S) (cl : S.ClosedAt label R) (O : Set P) :
    T.ClosedAt (fun i : O => label i.val) (S.boundaryAt R label O) := by
  intro s x hx
  choose z hz fit eqn using hx
  let rows (j : Fin (m+2)) := fromTuple (z j) (fit j)
  let y (i) := S.op (label i) (fun j => rows j i)
  refine ⟨fun i => (y i).val,cl s rows hz,fun i => (y i).property,fun i => ?_⟩
  have equal : (fun j => rows j i.val) = domainIncl inc.subset (label i.val) ∘ (fun j => x j i) :=
    funext (fun j => Subtype.ext (eqn j i))
  exact (congrArg Subtype.val (congrArg (S.op _) equal)).trans
    (congrArg Subtype.val (inc.hom (label i.val) s (fun j => x j i))).symm

theorem NonlinearPrefix.markInside [Finite A] {H : StrategyStage V A m → Prop} {F}
    (p : NonlinearPrefix H T F) (inc : T.Inside S) : NonlinearPrefix (fun U => H U ∧ U.Inside S) T F := by
  induction p with
  | nil U h => exact .nil U ⟨h,inc⟩
  | cons h e nl _ ih => exact .cons ⟨h,inc⟩ e nl (ih (e.toInside.trans inc))

/-- An initially feasible projected tuple in the final classes suffices
for the construction of all private domains in Case 2 of 9.9. Each linear
step uses the prescribed projections at that step. -/
theorem projected_linear_extension [Fintype P] [Nonempty P] [Fintype A]
    {F : StrategyStage V A m} {H : StrategyStage V A m → Prop} {O : Set P}
    (p : ProjectedPrefix H R label O S F) (sd : ∀ T, H T → T.SubdirectAt label R)
    (cl : ∀ T, H T → T.ClosedAt label R) (bf : ∀ i, BinaryFree (singleAlg (F.op (label i))))
    {C : (j : O) → Set (DomainAt F.domains (label j.val))}
    (minC : ∀ j, Minimal (fun U => U.Nonempty ∧ LinearStrategyBlock (F.op _) U) (C j))
    (old : ∃ x ∈ R, S.Fits label x ∧ F.Pinned label O C x) :
    ∃ B : (i : P) → Set (DomainAt F.domains (label i)),
      (∀ i, (B i).Nonempty ∧ LinearStrategyBlock (F.op _) (B i)) ∧ (∀ j : O, B j.val = C j) ∧
      ∀ i a, a ∈ B i ↔ ∃ x : (j : P) → DomainAt F.domains (label j),
        (fun j => (x j).val) ∈ R ∧ (∀ j, x j ∈ B j) ∧ x i = a := by
  let RF := {x : (i : P) → DomainAt F.domains (label i) | (fun i => (x i).val) ∈ R}
  have direct : CoordinateSubdirect RF := by
    intro i a; obtain ⟨x,hx,fit,e⟩ := (sd _ p.toPrefix.last).2 i a
    exact ⟨fromTuple x fit,hx,Subtype.ext e⟩
  have blocks (j : O) : StrategyKind.Block .linear (F.op _) (C j) :=
    (minC j).1.2.sumFiber (F.special _).1.2.1 (minC j).1.1
  obtain ⟨y,hy,fy,py⟩ := p.pinned_final sd cl blocks old
  have hit : ∃ x ∈ RF, ∀ j : O, x j.val ∈ C j := by
    refine ⟨fromTuple y fy,hy,fun j => ?_⟩
    obtain ⟨c,hc,e⟩ := py j
    exact (show c = fromTuple y fy j.val from Subtype.ext e) ▸ hc
  obtain ⟨B,typed,same,_,proj⟩ := linear_hidden_domain_extension (cl _ p.toPrefix.last) direct
    (fun i => (F.special (label i)).1.2.1) bf O C minC hit
  exact ⟨B,typed,same,proj⟩

end ZhukCSP.StrategyStage
