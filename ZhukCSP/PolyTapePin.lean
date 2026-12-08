import ZhukCSP.PolyMeasuredFilter
import ZhukCSP.PolyCoordinateTape

namespace ZhukCSP.PolyFieldTape

open Search PolyLaws PolyLaws.Parameters PolyMixed PolyBitScans

variable {w : Op (Fin d) (a+2)} {D : State n d} {P : Parameters w D}

def Coordinates.pin (c : Coordinates P) (x : Space P.p P.dim) : State n d × Nat :=
  measuredFilter D (fun z => all Finset.univ fun j : (P.chart z.val.1).I =>
    let v := c.read x z.val.1 j
    let digit := (P.chart z.val.1).read ⟨z.val.2,z.property⟩ j
    let eqn := compareBits (((P.chart z.val.1).p j).log2+1) digit.val v.1.val
    (eqn.1,v.2+eqn.2+2))

theorem Coordinates.pin_ok (c : Coordinates P) (x : Space P.p P.dim) : (c.pin x).1 = P.pin x := by
  ext z; obtain ⟨v,a⟩ := z
  rw [Coordinates.pin,measuredFilter_mem,mem_pin]; apply exists_congr; intro h
  rw [all_ok,funext_iff]
  simp only [Finset.mem_univ,true_implies,c.read_ok]
  apply forall_congr'; intro j
  let _ : Fact ((P.chart v).p j).Prime := ⟨(P.chart v).prime j⟩
  exact (compareBits_ok _ _ _ ((ZMod.val_lt _).trans Nat.lt_log2_self)
    ((ZMod.val_lt _).trans Nat.lt_log2_self)).trans (ZMod.val_injective _).eq_iff

theorem Coordinates.pin_bits (c : Coordinates P) (x : Space P.p P.dim) (h : c.Bounded B fuel)
    (dim : ∀ i, P.dim i ≤ B) (pr : ∀ i, P.p i ≤ B) (dom : D.card ≤ B) (hd : d ≤ B) :
    (c.pin x).2 ≤ 160*(B+1)^6 := by
  have columns (v : Fin n) : Fintype.card (P.chart v).I ≤ B := by
    have cc := (P.chart v).card_bound
    have cd : Fintype.card (DomainAt D v) ≤ d := by
      simpa using Fintype.card_le_of_injective (fun a : DomainAt D v => a.val) Subtype.val_injective
    exact (Nat.le_of_lt (Nat.lt_two_pow_self)).trans (cc.trans (cd.trans hd))
  apply (measuredFilter_bits D _ (b := 145*(B+1)^5) ?_).trans
  · calc
      _ ≤ 1+B*(145*(B+1)^5+5) := by gcongr
      _ ≤ _ := by ring_nf; omega
  · intro z
    have col (j : (P.chart z.val.1).I) : (P.chart z.val.1).p j ≤ B := by
      rw [← c.modulus z.val.1 j]; exact pr _
    have le (j : (P.chart z.val.1).I) :=
      compareBits_bound (((P.chart z.val.1).p j).log2+1)
        (((P.chart z.val.1).read ⟨z.val.2,z.property⟩ j).val) ((c.read x _ j).1.val)
    apply (all_bits _ _ (B := 138*(B+1)^4) ?_).trans
    · simp only [Finset.card_univ]; calc
        _ ≤ B*(138*(B+1)^4+1+2)+1+1 := by gcongr; apply columns
        _ ≤ _ := by ring_nf; omega
    · intro j _
      have rd := c.read_bits x z.val.1 j h dim pr
      have log := (Nat.log2_le_self _).trans (col j)
      have eqn := le j
      change _+_+2 ≤ _
      have grow : B+1 ≤ (B+1)^4 := by simpa using Nat.pow_le_pow_right (Nat.zero_lt_succ B) (show 1 ≤ 4 by decide)
      omega

end ZhukCSP.PolyFieldTape
