import ZhukCSP.TreeAlgebra

namespace ZhukCSP

/-- Pin one variable to a subset of its actual domain. -/
def pinSet {D : Domains V A} (u : V) (B : Set (DomainAt D u)) (v : V) : Set A :=
  {a | v = u → a ∈ Subtype.val '' B}

def domainFiber (D E : Domains V A) (v : V) : Set (DomainAt D v) :=
  {a | (v,a.val) ∈ E}

/-- The endpoint test on reduced walks that is needed to extend a strategy. -/
def LoopsMeet (net : J → Table V A) {D : Domains V A} (u : V) (B : Set (DomainAt D u)) :=
  ∀ p : Walk net u u, ∃ a ∈ B, ∃ b ∈ B, p.Connects D a.val b.val

theorem cycle_loops_meet {net : J → Table V A} {D : Domains V A} (cc : CycleConsistent net D)
    {u} {B : Set (DomainAt D u)} (hne : B.Nonempty) : LoopsMeet net u B := by
  obtain ⟨a,ha⟩ := hne
  exact fun p => ⟨a,ha,a,ha,cc.2 u _ a.property p⟩

namespace SupportTree

variable {net : J → Table V A} {D : Domains V A}

abbrev At {v} (t : SupportTree net v) (u : V) := {p : t.Pos // t.label p = u}

def pinned {v} (t : SupportTree net v) (u : V) (B : Set (DomainAt D u)) : Set (t.relation D) :=
  {s | ∀ p : t.At u, coord p.val p.property s ∈ B}

theorem pinned_pair (one : OneConsistent net D) {v u} (t : SupportTree net v)
    {B : Set (DomainAt D u)} (loops : LoopsMeet net u B) (i j : t.At u) :
    ∃ s : t.relation D, coord i.val i.property s ∈ B ∧ coord j.val j.property s ∈ B := by
  obtain ⟨p,hp⟩ := t.occurrence_pair_extension one i.val j.val
  obtain ⟨a,ha,b,hb,h⟩ := loops (p.reindex i.property j.property)
  obtain ⟨s,hs,ea,eb⟩ := hp _ _ ((p.connects_reindex ..).mp h)
  exact ⟨realization hs,(show coord i.val i.property (realization hs) = a from Subtype.ext ea).symm ▸ ha,
    (show coord j.val j.property (realization hs) = b from Subtype.ext eb).symm ▸ hb⟩

theorem holds_pin_iff {u v} (t : SupportTree net v) (B : Set (DomainAt D u)) (a : A) :
    t.Holds (restrictDomains D (pinSet u B)) a ↔
      ∃ s ∈ t.pinned u B, (coord t.root t.label_root s).val = a := by
  rw [t.holds_iff_realizes]
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨hold,g⟩ := (t.realizes_restrict _ _).mp hz
    refine ⟨realization hold,fun p => ?_,he⟩
    obtain ⟨b,hb,e⟩ := g p.val p.property
    exact (show b = coord p.val p.property (realization hold) from Subtype.ext e) ▸ hb
  · rintro ⟨s,hs,he⟩
    refine ⟨fun p => (s.val p).val,(t.realizes_restrict _ _).mpr ⟨s.property,fun p e => ?_⟩,he⟩
    exact ⟨coord p e s,hs ⟨p,e⟩,rfl⟩

theorem pinned_root_image {v u} (t : SupportTree net v) (B : Set (DomainAt D u)) :
    {a : DomainAt D v | t.Holds (restrictDomains D (pinSet u B)) a.val} =
      coord t.root t.label_root '' t.pinned u B := by
  ext a
  exact (t.holds_pin_iff B a.val).trans
    ⟨fun ⟨s,h,e⟩ => ⟨s,h,Subtype.ext e⟩,fun ⟨s,h,e⟩ => ⟨s,h,congrArg Subtype.val e⟩⟩

end SupportTree
end ZhukCSP
