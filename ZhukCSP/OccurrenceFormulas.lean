import ZhukCSP.MinimalBoxProjection
import ZhukCSP.MixedTreePins

namespace ZhukCSP.StrategyStage

/-- Positions in a finite relation can have repeated variable labels.
Each realization uses one value for each position. -/
structure OccurrenceFormula (S : StrategyStage V A m) where
  Pos : Type
  finite : Fintype Pos
  label : Pos → V
  rows : Set (Pos → A)
  closed : S.ClosedAt label rows

namespace OccurrenceFormula

variable {V A Q : Type} {S : StrategyStage V A m}

instance (F : OccurrenceFormula S) : Fintype F.Pos := F.finite

def Holds (F : OccurrenceFormula S) (D : Domains V A) (x : F.Pos → A) :=
  x ∈ F.rows ∧ ∀ i, (F.label i,x i) ∈ D

def Output (F : OccurrenceFormula S) (D : Domains V A) (site : Q → F.Pos) (a : Q → A) :=
  ∃ x, F.Holds D x ∧ ∀ q, x (site q) = a q

/-- Apply the full-projection statement directly to a formula with hidden
occurrences. A boundary of size zero and repeated labels are permitted. -/
theorem full_reduced [Fintype A] [Fintype Q] (F : OccurrenceFormula S) {E : Domains V A} (le : E ⊆ S.domains)
    {K : StrategyKind (m+2)} (npc : K ≠ .pc) (bf : K = .linear → ∀ v, BinaryFree (singleAlg (S.op v)))
    (minC : ∀ v, Minimal (fun U => U.Nonempty ∧ DomainBlock K (S.op v) U) (domainFiber S.domains E v))
    (site : Q → F.Pos) (full : ∀ a, (∀ q, (F.label (site q),a q) ∈ S.domains) → F.Output S.domains site a)
    (hit : ∃ x, F.Holds E x) (a : Q → A) (ha : ∀ q, (F.label (site q),a q) ∈ E) : F.Output E site a := by
  classical
  obtain ⟨y,hy,fy⟩ := hit
  have initial (b : (q : Q) → DomainAt S.domains (F.label (site q))) :
      ∃ z : (i : F.Pos) → DomainAt S.domains (F.label i), (fun i => (z i).val) ∈ F.rows ∧
        ∀ q, z (site q) = b q := by
    obtain ⟨x,⟨h,fit⟩,e⟩ := full (fun q => (b q).val) (fun q => (b q).property)
    exact ⟨fromTuple x fit,h,fun q => Subtype.ext (e q)⟩
  obtain ⟨x,hx,pins,eqn⟩ := zhuk_8_3 (fun i => S.special (F.label i)) F.closed site initial
    npc (fun e q => bf e _) (fun i => (minC (F.label i)).1.2) (fun q => minC _)
    ⟨fromTuple y (fun i => le (fy i)),hy,fy⟩ (fun q => ⟨a q,le (ha q)⟩) ha
  exact ⟨_,⟨hx,pins⟩,fun q => congrArg Subtype.val (eqn q)⟩

theorem op_value_eq {v u : V} (h : v = u) {x : Tuple (DomainAt S.domains v) (m+2)}
    {y : Tuple (DomainAt S.domains u) (m+2)} (agree : ∀ k, (x k).val = (y k).val) :
    (S.op v x).val = (S.op u y).val := by
  subst u
  exact congrArg (fun t => (S.op v t).val) (funext fun k => Subtype.ext (agree k))

/-- A table as an occurrence formula, retaining agreement at repeated
columns. The valid rows at a later domain are obtained by restricting positions. -/
def atom (T : Table V A) (cl : T.CompatibleOn S.domains S.op) : OccurrenceFormula S where
  Pos := Fin T.arity
  finite := inferInstance
  label := T.scope
  rows := {x | x ∈ T.rows ∧ ∀ i j, T.scope i = T.scope j → x i = x j}
  closed := fun _ _ h => ⟨cl _ (fun k => (h k).1),fun i j e => op_value_eq e (fun k => (h k).2 i j e)⟩

theorem atom_holds {T : Table V A} {cl : T.CompatibleOn S.domains S.op} {D : Domains V A} {x} :
    (atom T cl).Holds D x ↔ T.Valid D x :=
  ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩

end OccurrenceFormula
end ZhukCSP.StrategyStage
