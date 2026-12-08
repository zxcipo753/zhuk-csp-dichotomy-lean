import ZhukCSP.LiteralThreeCopy
import ZhukCSP.JointCornerIteration

namespace ZhukCSP.CornerNetwork

variable {J L X H A : Type} {N : J → Table X A} {U : L → Table (X ⊕ H) A}

noncomputable def readSite (cut : Set X) (r : Fin 3) : Var X H → Var X H
  | .inl (false,x) => copySite cut r (.inl x)
  | .inr (none,h) => copySite cut r (.inr h)
  | v => v

theorem read_original (cut : Set X) (r : Fin 3) (v : X ⊕ H) :
    readSite cut r (original v) = copySite cut r v := by cases v <;> rfl

theorem parent_read (cut : Set X) (r : Fin 3) (v : Var X H) : parent (readSite cut r v) = parent v := by
  rcases v with ⟨b,x⟩ | ⟨o,h⟩
  · cases b <;> rfl
  · cases o <;> rfl

def exteriorCut (cut : Set X) : Set (exterior X H) := fun v =>
  match v.val with | .inl (false,x) => x ∈ cut | _ => False

theorem read_exterior (cut : Set X) (s : Var X H → A) (i : exterior X H) :
    let a (v : exterior X H) := s v.val
    let b (v : exterior X H) := s (readSite cut 1 v.val)
    s (readSite cut 0 i.val) = spliceTuple (exteriorCut cut) a b i ∧
      s (readSite cut 2 i.val) = spliceTuple (exteriorCut cut) b a i := by
  classical
  rcases i with ⟨⟨tag,x⟩ | ⟨o,h⟩,mem⟩
  · cases tag with
    | false =>
      by_cases hx : cut x <;>
        simp [spliceTuple,exteriorCut,readSite,copySite,side,hx,Set.Mem,Membership.mem]
    | true => simp [spliceTuple,readSite]
  · cases o with
    | none => exact (mem rfl).elim
    | some j => simp [spliceTuple,readSite]

/-- The old row assignments for all three corners, including the values on
private variables. Coordinates occurring only in the copied exterior keep
the values supplied by its solution. -/
theorem exterior_corner [Fintype (Var X H)] [Fintype A] (S : StrategyStage (X ⊕ H) A m)
    (cut : Set X) (s : Var X H → A)
    (sol : NetworkSolution (replaced N U cut) (variableDomains parent S.domains) s) :
    (fun i : exterior X H => s i.val) ∈ cornerExtension (exteriorCut cut)
      ((StrategyStage.onVars parent S).boundaryAt (StrategyStage.assignmentRows (old U)) id (exterior X H)) := by
  let Z := StrategyStage.onVars (parent : Var X H → X ⊕ H) S
  let O := exterior X H
  let b (i : O) := s (readSite cut 1 i.val)
  let R := Z.boundaryAt (StrategyStage.assignmentRows (old U)) id O
  have row (j : Fin 3) : (fun i : O => s (readSite cut j i.val)) ∈ R := by
    refine ⟨s ∘ readSite cut j,fun k => ?_,fun v => ?_,fun _ => rfl⟩
    · change (s ∘ readSite cut j) ∘ (old U k).scope ∈ (U k).rows
      rw [show (s ∘ readSite cut j) ∘ (old U k).scope =
          s ∘ (replaced N U cut (.inr (j,k))).scope from
        funext fun i => congrArg s (read_original cut j _)]
      exact sol.2 (.inr (j,k))
    · apply mem_variableDomains.mpr
      have h := mem_variableDomains.mp (sol.1 (readSite cut j v))
      rwa [parent_read] at h
  refine ⟨b,?_,row 1,?_⟩
  · exact (congrArg (· ∈ R) (funext (fun i => (read_exterior cut s i).1))).mp (row 0)
  · exact (congrArg (· ∈ R) (funext (fun i => (read_exterior cut s i).2))).mp (row 2)

end ZhukCSP.CornerNetwork
