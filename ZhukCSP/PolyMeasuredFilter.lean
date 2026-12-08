import ZhukCSP.PolyDomainScans

namespace ZhukCSP.PolyBitScans

/-- Retain the original key alongside the decision and the trace. The
injective maps on the two ends transfer records without a duplicate scan. -/
def traceTable (D : Finset A) (f : (z : D) → Bool × Nat) :=
  D.attach.map (⟨fun z => (z,f z),fun _ _ h => congrArg Prod.fst h⟩ : D ↪ D × (Bool × Nat))

theorem trace_iff (D : Finset A) (f : (z : D) → Bool × Nat) (y : D × (Bool × Nat)) :
    y ∈ traceTable D f ↔ y.2 = f y.1 := by
  cases y with
  | mk a b =>
    constructor
    · intro mem; obtain ⟨z,_,h⟩ := Finset.mem_map.mp mem; cases h; rfl
    · intro e; change b = f a at e; subst b; exact Finset.mem_map.mpr ⟨a,Finset.mem_attach _ _,rfl⟩

def measuredFilter (D : Finset A) (f : (z : D) → Bool × Nat) : Finset A × Nat :=
  let table := traceTable D f
  let hits := table.filter fun z => z.2.1
  let key : hits ↪ A := ⟨fun z => z.1.1.val,by
    intro a b eqn; apply Subtype.ext; apply Prod.ext
    · exact Subtype.ext eqn
    · have h := (trace_iff D f _).mp (Finset.filter_subset _ _ a.2)
      have k := (trace_iff D f _).mp (Finset.filter_subset _ _ b.2)
      exact h.trans ((congrArg f (Subtype.ext eqn)).trans k.symm)⟩
  let kept := hits.attach.map key
  (kept,1+(∑ z ∈ table, (z.2.2+(if z.2.1 then 5 else 4))))

theorem measuredFilter_mem (D : Finset A) (f : (z : D) → Bool × Nat) (a : A) :
    a ∈ (measuredFilter D f).1 ↔ ∃ h : a ∈ D, (f ⟨a,h⟩).1 = true := by
  constructor
  · intro mem
    obtain ⟨⟨⟨z,res⟩,inTab⟩,_,rfl⟩ := Finset.mem_map.mp mem
    have hit := Finset.mem_filter.mp inTab
    have e := (trace_iff D f _).mp hit.1
    exact ⟨z.2,e ▸ hit.2⟩
  · rintro ⟨h,yes⟩
    let z : D := ⟨a,h⟩
    have mem : (z,f z) ∈ (traceTable D f).filter (fun t => t.2.1) := Finset.mem_filter.mpr ⟨(trace_iff D f (z,f z)).mpr rfl,yes⟩
    exact Finset.mem_map.mpr ⟨⟨(z,f z),mem⟩,Finset.mem_attach _ _,rfl⟩

theorem measuredFilter_bits (D : Finset A) (f : (z : D) → Bool × Nat) (limit : ∀ z, (f z).2 ≤ b) :
    (measuredFilter D f).2 ≤ 1+D.card*(b+5) := by
  have item (z) (hz : z ∈ traceTable D f) : z.2.2+(if z.2.1 then 5 else 4) ≤ b+5 := by
    have h := (trace_iff D f z).mp hz; rw [h]; split <;> have := limit z.1 <;> omega
  have total := Finset.sum_le_sum item
  unfold measuredFilter; dsimp only
  simpa [traceTable] using Nat.add_le_add_left total 1

end ZhukCSP.PolyBitScans
