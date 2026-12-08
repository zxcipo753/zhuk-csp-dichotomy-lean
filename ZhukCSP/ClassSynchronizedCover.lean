import ZhukCSP.CoverRootCopies
import ZhukCSP.LocalTreeHistories

namespace ZhukCSP.Simplified

/- The variables of a disjoint family of coverings together with a fresh
representative of the common dividing class at the anchor. -/
namespace Synchronized

variable {I V J A Q : Type} [Finite I] [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}
    (K : I → CompatibleCover net S) (z : V)

abbrev Var := Option ((i : I) × (K i).Vars)

def port (i) (x : (K i).Vars) : Var K := some ⟨i,x⟩

def parent : Var K → V
  | none => z
  | some ⟨i,x⟩ => (K i).map.parent x

abbrev Tags := {p : (i : I) × (K i).Vars // (K p.1).map.parent p.2 = z}
abbrev Row := ((i : I) × (K i).Rows) ⊕ Tags K z

noncomputable def domains (D : Domains V A) : Domains (Var K) A := by
  classical
  let _ (i) := (K i).finiteVars
  let _ := Fintype.ofFinite (Var K)
  exact Finset.univ.filter (fun p => (parent K z p.1,p.2) ∈ D)

theorem mem_domains {D : Domains V A} (v a) : (v,a) ∈ domains K z D ↔ (parent K z v,a) ∈ D := by classical simp [domains]

noncomputable def table (key : A → Q) : Row K z → Table (Var K) A
  | .inl ⟨i,r⟩ => ((K i).child r).renameOn (port K i)
  | .inr t => by
    classical exact ⟨2,![none,some t.val],Finset.univ.filter (fun s => key (s 0) = key (s 1))⟩

omit [Finite I] in
theorem tag_mem (key : A → Q) (p : Tags K z) (x : Fin 2 → A) :
    x ∈ (table K z key (.inr p)).rows ↔ key (x 0) = key (x 1) := by
  classical
  unfold table
  exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

omit [Finite I] in
theorem tag_satisfied (key : A → Q) (p : Tags K z) (s : Var K → A) :
    (table K z key (.inr p)).Satisfied s ↔ key (s none) = key (s (some p.val)) := by
  exact tag_mem K z key p _

noncomputable def map (key : A → Q) : ExpandedCover net S.domains (table K z key) (domains K z S.domains) where
  parent := parent K z
  domain := mem_domains K z
  row
    | .inl ⟨i,r⟩ => ((K i).map.row r).relocate (port K i) (fun _ => rfl)
        (fun _ _ e => Sigma.mk.inj_iff.mp (Option.some.inj e) |>.2 |> eq_of_heq)
        (fun x a h => (mem_domains K z _ _).mpr (((K i).map.domain x a).mp h))
    | .inr t => by
      classical
      refine .diagonal z (fun j => ?_) (fun a ha => ?_)
      · fin_cases j <;> first | rfl | exact t.property
      · refine ⟨(tag_mem K z key t _).mpr rfl,fun j => ?_,fun _ _ _ => rfl⟩
        fin_cases j
        · exact (mem_domains K z _ _).mpr ha
        · exact (mem_domains K z _ _).mpr ((congrArg (fun v => (v,a) ∈ S.domains) t.property).mpr ha)

/-- The synchronized union is itself an expanded covering. All additional
constraints are genuine congruence rows on copies of the one anchor. -/
noncomputable def cover (key : A → Q) (w : Op Q (m+2))
    (hom : AlgHom (singleAlg (S.op z)) (singleAlg w) (fun a => key a.val)) : CompatibleCover net S where
  Vars := Var K
  Rows := Row K z
  finiteVars := by let _ (i) := (K i).finiteVars; exact inferInstanceAs (Finite (Option _))
  finiteRows := by
    let _ (i) := (K i).finiteRows; let _ (i) := (K i).finiteVars
    exact inferInstanceAs (Finite (((i : I) × (K i).Rows) ⊕ Tags K z))
  child := table K z key
  domains := domains K z S.domains
  map := map K z key
  closed
    | .inl ⟨i,r⟩ => by
      intro x h
      let y (k : Fin (m+2)) (j) : DomainAt (K i).domains (((K i).child r).scope j) :=
        ⟨(x k j).val,((K i).map.domain _ _).mpr ((mem_domains K z _ _).mp (x k j).property)⟩
      exact (K i).closed r y h
    | .inr t => by
      classical
      intro x h
      let a (k : Fin (m+2)) : DomainAt S.domains z := ⟨(x k (0 : Fin 2)).val,(mem_domains K z _ _).mp (x k (0 : Fin 2)).property⟩
      let b (k : Fin (m+2)) : DomainAt S.domains z := ⟨(x k (1 : Fin 2)).val,
        (congrArg (fun j => (j,(x k (1 : Fin 2)).val) ∈ S.domains) t.property).mp ((mem_domains K z _ _).mp (x k (1 : Fin 2)).property)⟩
      have er := TreeAtom.op_values_congr S.op t.property (x := fun k => (map K z key).domainEquiv (some t.val) (x k (1 : Fin 2)))
        (y := b) (fun _ => rfl)
      have eqn k : key (a k).val = key (b k).val := (tag_mem K z key t _).mp (h k)
      exact (tag_mem K z key t _).mpr ((hom () a).trans ((congrArg w (funext eqn)).trans
        ((hom () b).symm.trans (congrArg key er.symm))))

end Synchronized
end ZhukCSP.Simplified
