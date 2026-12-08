import ZhukCSP.TreeOccurrences

namespace ZhukCSP.SupportTree

variable {net : J → Table V A} {D : Domains V A}

theorem fill_root (one : OneConsistent net D) {v} (t : SupportTree net v) {a}
    (ha : (v,a) ∈ D) : ∃ s, t.Realizes D s ∧ s t.root = a :=
  (t.holds_iff_realizes a).mp (t.supported (fun _ h => h) one ha)

theorem root_mem_realization {v} {t : SupportTree net v} {s : t.Pos → A}
    (h : t.Realizes D s) : (v,s t.root) ∈ D := by
  simpa using mem_of_realizes h t.root

/-- Fill all branches of a row node, keeping the supplied realization on
one branch, or the two supplied realizations on two distinct branches. -/
theorem glue_row_one (one : OneConsistent net D) (r : J) (i k : Fin (net r).arity)
    (kids : (j : Fin (net r).arity) → SupportTree net ((net r).scope j))
    {x : (kids k).Pos → A} (hx : (kids k).Realizes D x) :
    ∃ s, (row r i kids).Realizes D s ∧ ∀ p, s ⟨k,p⟩ = x p := by
  classical
  obtain ⟨z,hz,ek⟩ := one _ (root_mem_realization hx) r k rfl
  choose y hy ey using fun j => (kids j).fill_root one (hz.2.1 j)
  let g := Function.update y k x
  have rows (j) : (kids j).Realizes D (g j) := by
    by_cases e : j = k
    · subst j; simpa [g] using hx
    · simpa [g,e] using hy j
  have roots (j) : g j (kids j).root = z j := by
    by_cases e : j = k
    · subst j; simpa [g] using ek.symm
    · simpa [g,e] using ey j
  exact ⟨fun p => g p.1 p.2,⟨(funext roots).symm ▸ hz,rows⟩,by simp [g]⟩

theorem glue_row_two (one : OneConsistent net D) (r : J) (i k l : Fin (net r).arity)
    (kids : (j : Fin (net r).arity) → SupportTree net ((net r).scope j))
    (ne : k ≠ l) {z} (hz : (net r).Valid D z)
    {x : (kids k).Pos → A} {y : (kids l).Pos → A}
    (hx : (kids k).Realizes D x) (hy : (kids l).Realizes D y)
    (ex : x (kids k).root = z k) (ey : y (kids l).root = z l) :
    ∃ s, (row r i kids).Realizes D s ∧ (∀ p, s ⟨k,p⟩ = x p) ∧ ∀ p, s ⟨l,p⟩ = y p := by
  classical
  choose u hu eu using fun j => (kids j).fill_root one (hz.2.1 j)
  let g := Function.update (Function.update u k x) l y
  have rows (j) : (kids j).Realizes D (g j) := by
    by_cases f : j = l
    · subst j; simpa [g] using hy
    by_cases e : j = k
    · subst j; simpa [g,ne] using hx
    · simpa [g,e,f] using hu j
  have roots (j) : g j (kids j).root = z j := by
    by_cases f : j = l
    · subst j; simpa [g] using ey
    by_cases e : j = k
    · subst j; simpa [g,ne] using ex
    · simpa [g,e,f] using eu j
  exact ⟨fun p => g p.1 p.2,⟨(funext roots).symm ▸ hz,rows⟩,by simp [g,ne],by simp [g]⟩

def PairExtension {v} (t : SupportTree net v) (D : Domains V A) (i j : t.Pos) :=
  ∃ p : Walk net (t.label i) (t.label j), ∀ a b, p.Connects D a b →
    ∃ s, t.Realizes D s ∧ s i = a ∧ s j = b

/-- Read an extension path with its right or left endpoint named by the
root variable. The occurrence serving as the root can lie deep in the tree. -/
theorem path_to_root {v} {t : SupportTree net v} {i : t.Pos} (h : t.PairExtension D i t.root) :
    ∃ p : Walk net (t.label i) v, ∀ a b, p.Connects D a b →
      ∃ s, t.Realizes D s ∧ s i = a ∧ s t.root = b := by
  obtain ⟨p,h⟩ := h
  exact ⟨p.reindex rfl t.label_root,fun a b g => h a b ((p.connects_reindex ..).mp g)⟩

theorem path_from_root {v} {t : SupportTree net v} {i : t.Pos} (h : t.PairExtension D t.root i) :
    ∃ p : Walk net v (t.label i), ∀ a b, p.Connects D a b →
      ∃ s, t.Realizes D s ∧ s t.root = a ∧ s i = b := by
  obtain ⟨p,h⟩ := h
  exact ⟨p.reindex t.label_root rfl,fun a b g => h a b ((p.connects_reindex ..).mp g)⟩

end ZhukCSP.SupportTree
