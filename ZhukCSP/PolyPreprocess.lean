import ZhukCSP.PolyQuotientKernels

namespace ZhukCSP.PolyPreprocess

def priority : CutKind → Nat
  | .binary => 0
  | .central => 1
  | .pc => 2
  | .affine => 3

abbrev Entry (A : Type) := Finset A × DomainCut A

def Eligible [Finite A] (w : Op A m) (D : Finset A) (c : DomainCut A) :=
  c.Genuine w D ∧ c.keep.Nonempty ∧ c.keep ⊂ D

/-- Runtime only compares finite sets and kind tags. Witnesses of algebraic
properties are used when proving the existence of the fixed table. -/
def lookup [DecidableEq A] (entries : List (Entry A)) (D : Finset A) : Option (DomainCut A) :=
  ((entries.find? (fun e => decide (e.1 = D))).map Prod.snd)

theorem exists_catalog [Fintype A] [DecidableEq A] {w : Op A m} (hw : SpecialWNU w) :
    ∃ entries : List (Entry A), entries.length ≤ 2 ^ Fintype.card A ∧
      (∀ D c, lookup entries D = some c →
        Eligible w D c ∧ ∀ b, Eligible w D b → priority c.kind ≤ priority b.kind) ∧
      (∀ D : Finset A, IsSubuniverse (singleAlg w) (D : Set A) → 1 < D.card →
        ∃ c, lookup entries D = some c) := by
  classical
  let live (D : Finset A) := ∃ c, Eligible w D c
  let ds := Finset.univ.filter live
  have best (D : ↥ds) : ∃ c, Eligible w D.val c ∧
      ∀ b, Eligible w D.val b → priority c.kind ≤ priority b.kind := by
    obtain ⟨c,hc⟩ := (Finset.mem_filter.mp D.property).2
    let P t := ∃ b, Eligible w D.val b ∧ priority b.kind = t
    have ex : ∃ t, P t := ⟨_,c,hc,rfl⟩
    obtain ⟨b,hb,eqn⟩ := Nat.find_spec ex
    exact ⟨b,hb,fun a ha => eqn ▸ Nat.find_min' ex ⟨a,ha,rfl⟩⟩
  choose pick spec using best
  let entries : List (Entry A) := (Finset.univ : Finset ↥ds).toList.map (fun D => (D.val,pick D))
  have mem (e : Entry A) : e ∈ entries ↔ ∃ x : ↥ds, e = (x.val,pick x) := by
    simp [entries,eq_comm]
  have atKey (x : ↥ds) : lookup entries x.val = some (pick x) := by
    unfold lookup
    cases h : entries.find? (fun e => decide (e.1 = x.val)) with
    | none =>
      have miss := List.find?_eq_none.mp h (x.val,pick x) ((mem _).mpr ⟨x,rfl⟩)
      simp at miss
    | some e =>
      obtain ⟨y,rfl⟩ := (mem _).mp (List.mem_of_find?_eq_some h)
      have eqn : y = x := Subtype.ext (of_decide_eq_true (show decide (y.val = x.val) = true from List.find?_some (p := fun e : Entry A => decide (e.1 = x.val)) h))
      subst y; rfl
  refine ⟨entries,?_,?_,?_⟩
  · simpa [entries,ds] using (Finset.card_le_univ ds)
  · intro D c h
    obtain ⟨e,he,ec⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨x,rfl⟩ := (mem _).mp (List.mem_of_find?_eq_some he)
    have eqn : x.val = D := of_decide_eq_true (show decide (x.val = D) = true from List.find?_some (p := fun e : Entry A => decide (e.1 = D)) he)
    subst D; cases ec; exact spec x
  · intro D hD hn
    obtain ⟨t,ht⟩ := exists_dispatch_table hw
    obtain ⟨c,_,hc,hp⟩ := ht D hD hn
    let x : ↥ds := ⟨D,Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,hc,hp⟩⟩
    exact ⟨_,atKey x⟩

end ZhukCSP.PolyPreprocess
