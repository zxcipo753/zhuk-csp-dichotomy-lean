import ZhukCSP.LinkedBridges

namespace ZhukCSP

variable {M : Alg S A} {θ φ ψ : Congruence M}

def ReflexiveBridge (F : Bridge θ φ) := ∀ a, F.rel (a,a) (a,a)

def AdjacentCongruences (θ φ : Congruence M) := ∃ F : Bridge θ φ, ReflexiveBridge F

def optimalDiagonal (θ : Congruence M) (a b : A) :=
  ∃ F : Bridge θ θ, ReflexiveBridge F ∧ F.rel (a,a) (b,b)

theorem ReflexiveBridge.comp {F : Bridge θ φ} {G : Bridge φ ψ}
    (hF : ReflexiveBridge F) (hG : ReflexiveBridge G) (irr : IrreducibleCongruence φ) :
    ReflexiveBridge (F.comp G irr) :=
  fun a => (F.comp_diagonal G irr a a).mpr ⟨a,hF a,hG a⟩

/-- A single reflexive bridge attains all pairs that occur in any reflexive
self-bridge. Composing with a reflexive bridge retains all old pairs. -/
theorem exists_optimal_bridge [Fintype A] (irr : IrreducibleCongruence θ) :
    ∃ F : Bridge θ θ, ReflexiveBridge F ∧ ∀ a b, F.rel (a,a) (b,b) ↔ optimalDiagonal θ a b := by
  classical
  have proper := irr
  obtain ⟨a,b,_,miss⟩ := proper
  let I := Bridge.identity θ ⟨a,b,miss⟩
  have base : ReflexiveBridge I := fun c => ⟨θ.refl c,θ.refl c⟩
  have aux (U : Finset (A × A)) : ∃ F : Bridge θ θ, ReflexiveBridge F ∧
      ∀ z ∈ U, optimalDiagonal θ z.1 z.2 → F.rel (z.1,z.1) (z.2,z.2) := by
    induction U using Finset.induction_on with
    | empty => exact ⟨I,base,by simp⟩
    | insert x U _ ih =>
      obtain ⟨F,rf,old⟩ := ih
      by_cases h : optimalDiagonal θ x.1 x.2
      · obtain ⟨G,rg,new⟩ := h
        refine ⟨F.comp G irr,rf.comp rg irr,fun y hy h => (F.comp_diagonal G irr _ _).mpr ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact ⟨y.1,rf _,new⟩
        · exact ⟨y.2,old y hy h,rg _⟩
      · refine ⟨F,rf,fun y hy p => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | q
        · exact (h p).elim
        · exact old y q p
  obtain ⟨F,rf,h⟩ := aux Finset.univ
  exact ⟨F,rf,fun a b => ⟨fun hab => ⟨F,rf,hab⟩,h (a,b) (Finset.mem_univ _)⟩⟩

def optimalCongruence [Fintype A] {θ : Congruence M} (irr : IrreducibleCongruence θ) : Congruence M where
  r := optimalDiagonal θ
  iseqv := {
    refl := by obtain ⟨F,hr,eqn⟩ := exists_optimal_bridge irr; exact fun a => (eqn a a).mp (hr a)
    symm := fun ⟨F,rf,h⟩ => ⟨F.flip,rf,h⟩
    trans := fun ⟨F,rf,h⟩ ⟨G,rg,g⟩ => ⟨F.comp G irr,rf.comp rg irr,(F.comp_diagonal G irr _ _).mpr ⟨_,h,g⟩⟩ }
  compat := by
    obtain ⟨F,_,eqn⟩ := exists_optimal_bridge irr
    intro s x y h
    exact (eqn _ _).mp (F.closed s (fun i => (x i,x i)) (fun i => (y i,y i))
      (fun i => (eqn _ _).mpr (h i)))

theorem optimalDiagonal_le_of_adjacent (irr : IrreducibleCongruence θ) (adj : AdjacentCongruences θ φ)
    {a b} (h : optimalDiagonal θ a b) : optimalDiagonal φ a b := by
  obtain ⟨F,rf⟩ := adj
  obtain ⟨G,rg,hg⟩ := h
  have rev : ReflexiveBridge F.flip := rf
  let L := F.flip.comp G irr
  exact ⟨L.comp F irr,(rev.comp rg irr).comp rf irr,(L.comp_diagonal F irr _ _).mpr
    ⟨b,(F.flip.comp_diagonal G irr _ _).mpr ⟨a,rf _,hg⟩,rf _⟩⟩

/-- Zhuk 6.4. Adjacent irreducible incidences give the same optimal
congruence, so either representative supplies the T3 linking relation. -/
theorem optimal_eq_of_adjacent [Fintype A] (left : IrreducibleCongruence θ)
    (right : IrreducibleCongruence φ) (adj : AdjacentCongruences θ φ) :
    (optimalCongruence left).r = (optimalCongruence right).r := by
  obtain ⟨F,hF⟩ := adj
  funext a b
  exact propext ⟨optimalDiagonal_le_of_adjacent left ⟨F,hF⟩,
    optimalDiagonal_le_of_adjacent right ⟨F.flip,hF⟩⟩

end ZhukCSP
