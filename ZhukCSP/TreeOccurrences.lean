import ZhukCSP.SupportTrees
import Mathlib.Data.Fintype.Sum

namespace ZhukCSP.SupportTree

variable {net : J → Table V A}

/-- Each leaf is a distinct occurrence. A glued root is represented by one
of its leaves. Equality at meets and at repeated table columns is imposed by
the realization relation. -/
def Pos : {v : V} → SupportTree net v → Type
  | _, .leaf _ => Unit
  | _, .meet l r => l.Pos ⊕ r.Pos
  | _, .row _ _ kids => (j : _) × (kids j).Pos

instance finitePos {v} (t : SupportTree net v) : Finite t.Pos := by
  induction t with
  | leaf => exact inferInstanceAs (Finite Unit)
  | meet l r hl hr =>
    let := Fintype.ofFinite l.Pos
    let := Fintype.ofFinite r.Pos
    exact inferInstanceAs (Finite (l.Pos ⊕ r.Pos))
  | row r i kids ih =>
    let (j : Fin (net r).arity) := Fintype.ofFinite (kids j).Pos
    exact inferInstanceAs (Finite ((j : _) × (kids j).Pos))

def label : {v : V} → (t : SupportTree net v) → t.Pos → V
  | _, .leaf u, _ => u
  | _, .meet l r, p => Sum.elim l.label r.label p
  | _, .row _ _ kids, p => (kids p.1).label p.2

def root : {v : V} → (t : SupportTree net v) → t.Pos
  | _, .leaf _ => ()
  | _, .meet l _ => Sum.inl l.root
  | _, .row _ i kids => ⟨i,(kids i).root⟩

@[simp] theorem label_root {v} (t : SupportTree net v) : t.label t.root = v := by
  induction t with
  | leaf => rfl
  | meet l r hl hr => exact hl
  | row r i kids ih => exact ih i

def Realizes (D : Domains V A) : {v : V} → (t : SupportTree net v) → (t.Pos → A) → Prop
  | _, .leaf u, s => (u,s ()) ∈ D
  | _, .meet l r, s => l.Realizes D (s ∘ Sum.inl) ∧ r.Realizes D (s ∘ Sum.inr) ∧
      s (.inl l.root) = s (.inr r.root)
  | _, .row r _ kids, s => (net r).Valid D (fun j => s ⟨j,(kids j).root⟩) ∧
      ∀ j, (kids j).Realizes D (fun p => s ⟨j,p⟩)

theorem mem_of_realizes {D : Domains V A} {v} {t : SupportTree net v} {s : t.Pos → A}
    (h : t.Realizes D s) (p : t.Pos) : (t.label p,s p) ∈ D := by
  induction t with
  | leaf => cases p; exact h
  | meet l r hl hr => cases p with
    | inl a => exact hl h.1 a
    | inr b => exact hr h.2.1 b
  | row r i kids ih => obtain ⟨j,q⟩ := p; exact ih j (h.2 j) q

theorem holds_iff_realizes {D : Domains V A} {v} (t : SupportTree net v) (a : A) :
    t.Holds D a ↔ ∃ s, t.Realizes D s ∧ s t.root = a := by
  induction t generalizing a with
  | leaf => exact ⟨fun h => ⟨fun _ => a,h,rfl⟩,fun ⟨s,h,e⟩ => e ▸ h⟩
  | meet l r hl hr =>
    constructor
    · rintro ⟨lives,also⟩
      obtain ⟨s,hs,es⟩ := (hl a).mp lives
      obtain ⟨u,hu,eu⟩ := (hr a).mp also
      exact ⟨Sum.elim s u,⟨hs,hu,es.trans eu.symm⟩,es⟩
    · rintro ⟨s,h,e⟩
      exact ⟨(hl a).mpr ⟨_,h.1,e⟩,(hr a).mpr ⟨_,h.2.1,h.2.2.symm.trans e⟩⟩
  | row r i kids ih =>
    constructor
    · rintro ⟨z,hz,ei,h⟩
      choose s hs he using fun j => (ih j (z j)).mp (h j)
      exact ⟨fun p => s p.1 p.2,⟨(funext he).symm ▸ hz,hs⟩,(he i).trans ei⟩
    · rintro ⟨s,h,e⟩
      exact ⟨_,h.1,e,fun j => (ih j _).mpr ⟨_,h.2 j,rfl⟩⟩

theorem realizes_restrict {D : Domains V A} (C : V → Set A) {v}
    (t : SupportTree net v) (s : t.Pos → A) :
    t.Realizes (restrictDomains D C) s ↔ t.Realizes D s ∧ ∀ p, s p ∈ C (t.label p) := by
  classical
  induction t with
  | leaf u => exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1,fun () => (Finset.mem_filter.mp h).2⟩,
      fun h => Finset.mem_filter.mpr ⟨h.1,h.2 ()⟩⟩
  | meet l r hl hr =>
    constructor
    · intro h
      obtain ⟨a,b⟩ := (hl _).mp h.1
      obtain ⟨c,d⟩ := (hr _).mp h.2.1
      exact ⟨⟨a,c,h.2.2⟩,fun p => Sum.rec b d p⟩
    · rintro ⟨h,g⟩
      exact ⟨(hl _).mpr ⟨h.1,fun p => g (.inl p)⟩,(hr _).mpr ⟨h.2.1,fun p => g (.inr p)⟩,h.2.2⟩
  | row r i kids ih =>
    constructor
    · intro h
      refine ⟨⟨⟨h.1.1,fun j => (Finset.mem_filter.mp (h.1.2.1 j)).1,h.1.2.2⟩,
        fun j => ((ih j _).mp (h.2 j)).1⟩,fun ⟨j,p⟩ => ((ih j _).mp (h.2 j)).2 p⟩
    · rintro ⟨h,g⟩
      refine ⟨⟨h.1.1,fun j => Finset.mem_filter.mpr ⟨h.1.2.1 j,?_⟩,h.1.2.2⟩,
        fun j => (ih j _).mpr ⟨h.2 j,fun p => g ⟨j,p⟩⟩⟩
      simpa [label] using g ⟨j,(kids j).root⟩

end ZhukCSP.SupportTree
