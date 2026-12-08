import ZhukCSP.CoverClassSpectra

namespace ZhukCSP.Simplified.CompatibleCover

variable {V J A : Type} [Fintype A] {S : StrategyStage V A m} {net : J → Table V A} (F : CompatibleCover net S)

noncomputable def weakenedTables (r : F.Rows) : F.Rows → Table F.Vars A := by
  classical exact Function.update F.child r ((F.child r).cover F.map.stage.op)

theorem weakened_here (r : F.Rows) : F.weakenedTables r r = (F.child r).cover F.map.stage.op := by
  classical exact Function.update_self ..

theorem weakened_else {r j : F.Rows} (ne : j ≠ r) : F.weakenedTables r j = F.child j := by
  classical exact Function.update_of_ne ne ..

noncomputable def weakeningMap (r : F.Rows) : ExpandedCover F.child F.domains (F.weakenedTables r) F.domains where
  parent := id
  domain _ _ := Iff.rfl
  row j := by
    by_cases e : j = r
    · subst j; rw [F.weakened_here]
      exact .weak r id (fun _ => rfl) (fun _ _ h => h) (fun _ h => (F.child r).valid_cover F.map.stage.op h)
    · rw [F.weakened_else e]; exact .weak j id (fun _ => rfl) (fun _ _ h => h) (fun _ h => h)

/-- A literal enlargement in the same class of finite compatible coverings.
The new table is the intersection of all strict compatible weakenings. -/
noncomputable def enlargeRow (r : F.Rows) : CompatibleCover net S where
  Vars := F.Vars
  Rows := F.Rows
  finiteVars := F.finiteVars
  finiteRows := F.finiteRows
  child := F.weakenedTables r
  domains := F.domains
  map := F.map.comp (F.weakeningMap r)
  closed j := by
    change (F.weakenedTables r j).CompatibleOn F.domains F.map.stage.op
    by_cases e : j = r
    · subst j; rw [F.weakened_here]; exact (F.child r).compatible_onScope (relationCover_closed _ _)
    · rw [F.weakened_else e]; exact F.closed j

theorem enlarged_solution (r : F.Rows) (x : DomainAssignment F.domains) :
    x ∈ tableSolutions (F.enlargeRow r).child F.domains ↔
      (∀ j, j ≠ r → (F.child j).Satisfied x.values) ∧ ((F.child r).cover F.map.stage.op).Satisfied x.values := by
  constructor
  · exact fun h => ⟨fun j ne => F.weakened_else ne ▸ h j,F.weakened_here r ▸ h r⟩
  · rintro ⟨other,weak⟩ j
    change (F.weakenedTables r j).Satisfied x.values
    by_cases e : j=r
    · subst j; rwa [F.weakened_here]
    · rw [F.weakened_else e]; exact other j e

theorem spectrum_enlarge (r : F.Rows) (u : V) (key : A → Q) :
    F.spectrum u key ⊆ (F.enlargeRow r).spectrum u key :=
  spectrum_mono F (F.enlargeRow r) (F.weakeningMap r) (fun _ => rfl) u key

end ZhukCSP.Simplified.CompatibleCover
