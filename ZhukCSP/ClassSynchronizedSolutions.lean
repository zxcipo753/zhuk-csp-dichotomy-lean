import ZhukCSP.ClassSynchronizedCover
import ZhukCSP.SimultaneousClassTrees

namespace ZhukCSP.Simplified.Synchronized

variable {I V J A Q : Type} [Finite I] [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}
    (K : I → CompatibleCover net S) (z : V) (key : A → Q)

def feasibleClass (D : Domains V A) (i : I) (q : Q) :=
  ∃ s, (∀ x, ((K i).map.parent x,s x) ∈ D) ∧ (∀ r, ((K i).child r).Satisfied s) ∧
    ∀ x, (K i).map.parent x = z → key (s x) = q

/-- A synchronized covering has a solution in a parent box precisely
when all of its members realize the same represented anchor class. -/
theorem solution_iff (D : Domains V A) :
    (∃ s, NetworkSolution (table K z key) (domains K z D) s) ↔
      ∃ a, (z,a) ∈ D ∧ ∀ i, feasibleClass K z key D i (key a) := by
  constructor
  · rintro ⟨s,dom,rows⟩
    refine ⟨s none,(mem_domains K z _ _).mp (dom none),fun i => ⟨s ∘ port K i,fun x => ?_,fun r => rows (.inl ⟨i,r⟩),?_⟩⟩
    · exact (mem_domains K z _ _).mp (dom (port K i x))
    · intro x name
      exact ((tag_satisfied K z key ⟨⟨i,x⟩,name⟩ s).mp (rows (.inr ⟨⟨i,x⟩,name⟩))).symm
  · rintro ⟨a,live,across⟩
    choose s dom rows same using across
    let lift : Var K → A | none => a | some ⟨i,x⟩ => s i x
    refine ⟨lift,fun v => (mem_domains K z _ _).mpr (by cases v with
      | none => exact live
      | some p => exact dom p.1 p.2),?_⟩
    rintro (⟨i,r⟩ | p)
    · exact rows i r
    · exact (tag_satisfied K z key p lift).mpr (same _ _ p.property).symm

/-- If all other components realize the same class, changing one row of
the distinguished component suffices to recover that class in the whole
cover. All weakenings are evaluated in the original unrestricted domains. -/
theorem weakened_component (D : Domains V A) (le : D ⊆ S.domains)
    (w : Op Q (m+2)) (hom : AlgHom (singleAlg (S.op z)) (singleAlg w) (fun a => key a.val))
    (i : I) (r : (K i).Rows) {a : A} (atRoot : (z,a) ∈ D)
    (other : ∀ j, j ≠ i → feasibleClass K z key D j (key a))
    (x : DomainAssignment (K i).domains) (inside : ∀ v, ((K i).map.parent v,(x v).val) ∈ D)
    (pins : ∀ v, (K i).map.parent v=z → key (x v).val = key a)
    (rows : ∀ s, s ≠ r → ((K i).child s).Satisfied x.values)
    (weak : (((K i).child r).cover (K i).map.stage.op).Satisfied x.values) :
    let F := cover K z key w hom
    let mark : F.Rows := .inl ⟨i,r⟩
    ∃ y : DomainAssignment F.domains, (∀ v, (F.map.parent v,(y v).val) ∈ D) ∧
      (∀ k, k ≠ mark → (F.child k).Satisfied y.values) ∧ ((F.child mark).cover F.map.stage.op).Satisfied y.values := by
  classical
  intro F mark
  obtain ⟨s,root,dom,choices⟩ : ∃ s : (j : I) → (K j).Vars → A, s i = x.values ∧
      (∀ j v, ((K j).map.parent v,s j v) ∈ D) ∧
      ∀ j, (∀ v, (K j).map.parent v=z → key (s j v) = key a) ∧
        (j ≠ i → ∀ k, ((K j).child k).Satisfied (s j)) := by
    have h (j) : ∃ t : (K j).Vars → A, (∀ e : j=i, e ▸ t = x.values) ∧
        (∀ v, ((K j).map.parent v,t v) ∈ D) ∧
        (∀ v, (K j).map.parent v=z → key (t v) = key a) ∧ (j ≠ i → ∀ k, ((K j).child k).Satisfied t) := by
      by_cases e : j=i
      · subst j; exact ⟨x.values,fun _ => rfl,inside,pins,fun no => (no rfl).elim⟩
      · obtain ⟨t,d,good,p⟩ := other j e; exact ⟨t,fun eqn => (e eqn).elim,d,p,fun _ => good⟩
    choose s atI d data using h
    exact ⟨s,atI i rfl,d,data⟩
  let raw : Var K → A | none => a | some ⟨j,v⟩ => s j v
  have mem (v : Var K) : (parent K z v,raw v) ∈ D := by cases v with
    | none => exact atRoot
    | some p => exact dom p.1 p.2
  let y : DomainAssignment F.domains := fun v => ⟨raw v,(mem_domains K z _ _).mpr (le (mem v))⟩
  refine ⟨y,mem,?_,?_⟩
  · rintro (⟨j,k⟩ | t) ne
    · by_cases e : j=i
      · subst j; change ((K i).child k).Satisfied (s i)
        exact root.symm ▸ rows k (fun eqn => ne (congrArg (fun l => Sum.inl (Sigma.mk i l)) eqn))
      · exact (choices j).2 e k
    · exact (tag_satisfied K z key t raw).mpr ((choices _).1 _ t.property).symm
  · have names (v b) : (port K i v,b) ∈ F.domains ↔ (v,b) ∈ (K i).domains :=
      (mem_domains K z _ _).trans (((K i).map.domain _ _).symm)
    apply (((K i).child r).cover_on_root_copy (w := (K i).map.stage.op) (w' := F.map.stage.op) (port K i) names (fun _ _ => rfl) y).mpr
    change (((K i).child r).cover (K i).map.stage.op).Satisfied (s i)
    exact root.symm ▸ weak

end ZhukCSP.Simplified.Synchronized
