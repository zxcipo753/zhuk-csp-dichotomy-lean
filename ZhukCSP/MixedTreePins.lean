import ZhukCSP.Theorem826
import ZhukCSP.PCStrategyTraces

namespace ZhukCSP

/-- Network hypotheses at a strategy stage do not include cycle consistency. -/
def StrategyStage.OneOn (net : J → Table V A) (S : StrategyStage V A m) :=
  OneConsistent net S.domains ∧ (∀ v, ∃ a, (v,a) ∈ S.domains) ∧ ∀ r, (net r).CompatibleOn S.domains S.op

namespace SupportTree

variable {net : J → Table V A} {v : V} (t : SupportTree net v)

def pattern : Set (t.Pos → A) := {x | ∃ E, t.Realizes E x}

theorem realizes_pattern (D : Domains V A) (x : t.Pos → A) :
    t.Realizes D x ↔ x ∈ t.pattern ∧ ∀ i, (t.label i,x i) ∈ D := by
  classical
  constructor
  · exact fun h => ⟨⟨D,h⟩,mem_of_realizes h⟩
  · rintro ⟨⟨E,h⟩,fits⟩
    exact (t.realizes_inside_iff (D := E ∪ D) Finset.subset_union_right x).mpr
      ⟨t.realizes_mono Finset.subset_union_left h,fits⟩

theorem pattern_subdirect {S : StrategyStage V A m} (h : S.OneOn net) : S.SubdirectAt t.label t.pattern := by
  have onto (p : t.Pos) (a : DomainAt S.domains (t.label p)) :
      ∃ x ∈ t.pattern, S.Fits t.label x ∧ x p = a.val := by
    obtain ⟨z,e⟩ := t.coord_onto h.1 p rfl a
    exact ⟨_,⟨_,z.property⟩,fun i => (z.val i).property,congrArg Subtype.val e⟩
  obtain ⟨a,ha⟩ := h.2.1 (t.label t.root)
  obtain ⟨x,hx,fit,_⟩ := onto t.root ⟨a,ha⟩
  exact ⟨⟨x,hx,fit⟩,onto⟩

theorem pattern_closed {S : StrategyStage V A m} (h : S.OneOn net) : S.ClosedAt t.label t.pattern := by
  intro s x hx
  have real (j) := (t.realizes_pattern S.domains (fun i => (x j i).val)).mpr
    ⟨hx j,fun i => (x j i).property⟩
  exact ⟨S.domains,t.realizes_pointwise h.2.2 _ real _ (fun p => ⟨fun k => x k p,fun _ => rfl,rfl⟩)⟩

/-- Zhuk 8.26.1 on the occurrences of an actual tree. Any two occurrences
of the same variable can both meet the prescribed final nonlinear block. -/
theorem mixed_pin_pair [Fintype A] {J₀ F : StrategyStage V A m}
    (path : StrategyStage.Prefix (StrategyStage.OneOn net) J₀ F) (cc : CycleConsistent net J₀.domains)
    {K : StrategyKind (m+2)} (nk : K ≠ .linear) {u : V} {B : Set (DomainAt F.domains u)}
    (hb : K.Block (F.op u) B) (ne : B.Nonempty) (i j : t.At u) :
    ∃ z : t.relation F.domains, coord i.val i.property z ∈ B ∧ coord j.val j.property z ∈ B := by
  classical
  let := Fintype.ofFinite t.Pos
  let : Nonempty t.Pos := ⟨t.root⟩
  let O : Set t.Pos := {p | p = i.val ∨ p = j.val}
  have lbl (p : O) : t.label p.val = u := p.property.elim (fun e => e ▸ i.property) (fun e => e ▸ j.property)
  let C (p : O) : Set (DomainAt F.domains (t.label p.val)) := {a | a.val ∈ Subtype.val '' B}
  have block {v : V} (e : v = u) : K.Block (F.op v) {a : DomainAt F.domains v | a.val ∈ Subtype.val '' B} := by
    subst v
    rwa [show {a : DomainAt F.domains u | a.val ∈ Subtype.val '' B} = B from
      Set.ext (fun a => ⟨fun ⟨b,hb,e⟩ => (Subtype.ext e : b = a) ▸ hb,fun h => ⟨a,h,rfl⟩⟩)]
  obtain ⟨a,ha⟩ := ne
  obtain ⟨x,hx,ei,ej⟩ := t.equal_parent_pair cc i.val j.val i.property j.property (path.inside.subset a.property)
  have initial : J₀.Fits t.label x ∧ F.Pinned t.label O C x := by
    refine ⟨mem_of_realizes hx,fun p => ?_⟩
    have e : a.val = x p.val := p.property.elim (fun h => h ▸ ei.symm) (fun h => h ▸ ej.symm)
    exact ⟨⟨_,(congrArg (fun v => (v,a.val) ∈ F.domains) (lbl p)).mpr a.property⟩,⟨a,ha,rfl⟩,e⟩
  obtain ⟨y,hy,fit,pin⟩ := path.pinned_final (fun _ => t.pattern_subdirect) (fun _ => t.pattern_closed)
    nk (fun p => block (lbl p)) ⟨x,⟨_,hx⟩,initial⟩
  let z := realization ((t.realizes_pattern _ _).mpr ⟨hy,fit⟩)
  have atPin (p : t.At u) (ho : p.val ∈ O) : coord p.val p.property z ∈ B := by
    obtain ⟨_,⟨b,hb,e⟩,ey⟩ := pin ⟨p.val,ho⟩
    exact (show b = coord p.val p.property z from Subtype.ext (e.trans ey)) ▸ hb
  exact ⟨z,atPin i (.inl rfl),atPin j (.inr rfl)⟩

end SupportTree
end ZhukCSP
