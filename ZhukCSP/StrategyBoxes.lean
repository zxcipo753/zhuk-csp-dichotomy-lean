import ZhukCSP.TreePins

namespace ZhukCSP

noncomputable def boxDomains (D : Domains V A) (C : ∀ v, Set (DomainAt D v)) : Domains V A :=
  restrictDomains D fun v => Subtype.val '' C v

theorem mem_boxDomains {D : Domains V A} {C : ∀ v, Set (DomainAt D v)} {v}
    (a : DomainAt D v) : (v,a.val) ∈ boxDomains D C ↔ a ∈ C v := by
  classical
  exact ⟨fun h => by obtain ⟨b,hb,e⟩ := (Finset.mem_filter.mp h).2; exact (Subtype.ext e : b=a) ▸ hb,
    fun h => Finset.mem_filter.mpr ⟨a.property,a,h,rfl⟩⟩

def refineAt (D E : Domains V A) (u : V) (B : Set (DomainAt D u)) (v : V) : Set (DomainAt D v) :=
  {a | (v,a.val) ∈ E ∧ a.val ∈ pinSet u B v}

theorem refineAt_same {D E : Domains V A} {u} {B : Set (DomainAt D u)}
    (le : B ⊆ domainFiber D E u) : refineAt D E u B u = B := by
  ext a
  exact ⟨fun h => by obtain ⟨b,hb,e⟩ := h.2 rfl; exact (Subtype.ext e : b=a) ▸ hb,
    fun h => ⟨le h,fun _ => ⟨a,h,rfl⟩⟩⟩

theorem refineAt_other {D E : Domains V A} {u v} {B : Set (DomainAt D u)} (e : v ≠ u) :
    refineAt D E u B v = domainFiber D E v := by
  ext a; exact ⟨fun h => h.1,fun h => ⟨h,fun f => (e f).elim⟩⟩

namespace SupportTree

variable {net : J → Table V A} {D E : Domains V A}

def box {v} (t : SupportTree net v) (C : ∀ v, Set (DomainAt D v)) : Set (t.relation D) :=
  {s | ∀ p, s.val p ∈ C (t.label p)}

theorem box_root_image {v} (t : SupportTree net v) (C : ∀ v, Set (DomainAt D v)) :
    {a : DomainAt D v | t.Holds (boxDomains D C) a.val} = coord t.root t.label_root '' t.box C := by
  ext a
  change t.Holds _ a.val ↔ _
  rw [t.holds_iff_realizes]
  constructor
  · rintro ⟨s,h,e⟩
    obtain ⟨hs,hc⟩ := (t.realizes_restrict _ _).mp h
    refine ⟨realization hs,fun p => ?_,Subtype.ext e⟩
    obtain ⟨b,hb,eqn⟩ := hc p
    exact (show b = (realization hs).val p from Subtype.ext eqn) ▸ hb
  · rintro ⟨s,hs,e⟩
    exact ⟨fun p => (s.val p).val,(t.realizes_restrict _ _).mpr
      ⟨s.property,fun p => ⟨s.val p,hs p,rfl⟩⟩,congrArg Subtype.val e⟩

theorem realizes_mono (le : E ⊆ D) {v} (t : SupportTree net v) {s} (h : t.Realizes E s) :
    t.Realizes D s := by
  induction t with
  | leaf => exact le h
  | meet l r hl hr => exact ⟨hl h.1,hr h.2.1,h.2.2⟩
  | row r i kids ih => exact ⟨⟨h.1.1,fun j => le (h.1.2.1 j),h.1.2.2⟩,fun j => ih j (h.2 j)⟩

theorem extend_inside (le : E ⊆ D) (one : OneConsistent net E) {v} (t : SupportTree net v)
    (p : t.Pos) {a} (ha : (t.label p,a) ∈ E) :
    ∃ s ∈ t.box (domainFiber D E), (s.val p).val = a := by
  obtain ⟨z,hz⟩ := coord_onto one p rfl ⟨a,ha⟩
  exact ⟨realization (t.realizes_mono le z.property),fun j => (z.val j).property,congrArg Subtype.val hz⟩

/-- In a one-consistent subdomain, one pin extends to the whole tree.
For two new pins at the selected variable, use the loop in the old domains.
This also treats pairs containing an old pin and a new pin. -/
theorem refineAt_pairs (old : OneConsistent net D) (le : E ⊆ D) (one : OneConsistent net E)
    (inh : ∀ v, ∃ a, (v,a) ∈ E) {u} {B : Set (DomainAt D u)} (hb : B.Nonempty)
    (sub : B ⊆ domainFiber D E u) (loops : LoopsMeet net u B)
    {v} (t : SupportTree net v) (p q : t.Pos) :
    ∃ s : t.relation D, s.val p ∈ refineAt D E u B (t.label p) ∧ s.val q ∈ refineAt D E u B (t.label q) := by
  obtain ⟨b,hin⟩ := hb
  have mixed (i j : t.Pos) (hi : t.label i = u) (hj : t.label j ≠ u) :
      ∃ s : t.relation D, s.val i ∈ refineAt D E u B (t.label i) ∧ s.val j ∈ refineAt D E u B (t.label j) := by
    obtain ⟨s,hs,e⟩ := t.extend_inside le one i (show (t.label i,b.val) ∈ E by rw [hi]; exact sub hin)
    exact ⟨s,⟨hs i,fun _ => ⟨b,hin,e.symm⟩⟩,⟨hs j,fun f => (hj f).elim⟩⟩
  by_cases hp : t.label p = u
  · by_cases hq : t.label q = u
    · obtain ⟨s,h,k⟩ := t.pinned_pair old loops ⟨p,hp⟩ ⟨q,hq⟩
      have pin {i : t.Pos} (hi : t.label i = u) (h : coord i hi s ∈ B) :
          s.val i ∈ refineAt D E u B (t.label i) :=
        ⟨(congrArg (fun z => (z,(s.val i).val) ∈ E) hi).mpr (sub h),fun _ => ⟨_,h,rfl⟩⟩
      exact ⟨s,pin hp h,pin hq k⟩
    · exact mixed p q hp hq
  · by_cases hq : t.label q = u
    · obtain ⟨s,h,k⟩ := mixed q p hq hp; exact ⟨s,k,h⟩
    · obtain ⟨a,ha⟩ := inh (t.label p)
      obtain ⟨s,hs,_⟩ := t.extend_inside le one p ha
      exact ⟨s,⟨hs p,fun f => (hp f).elim⟩,⟨hs q,fun f => (hq f).elim⟩⟩

end SupportTree
end ZhukCSP
