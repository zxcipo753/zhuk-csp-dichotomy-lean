import ZhukCSP.PolyChartCatalog
import ZhukCSP.PolyRestrictionLaws

namespace ZhukCSP.PolyPreprocess

open Search PolyLinear PolyLaws

variable {w : Op (Fin d) m} {D : State n d}

def asFibre (v : Fin n) : DomainAt D v ≃ ↥(fibre D v) where
  toFun a := ⟨a.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.property⟩⟩
  invFun a := ⟨a.val,(Finset.mem_filter.mp a.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decode only bounded residues and moduli from the fixed table. Its
certificate supplies the algebraic laws after the finite lookup. -/
def decode (dom : DomainsClosed (fun _ => w) D) (v : Fin n) (cols : ChartData d)
    (cert : ChartExact w (fibre D v) cols) : Chart (domainOp dom v) where
  I := Fin cols.length
  p i := (cols.get i).modulus
  prime i := (cert.choose_spec.2.1 _ (cols.get_mem i)).1
  read a i := ((cols.get i).residues.get a.val : Nat)
  onto t := by
    have frame := cert.choose_spec
    let _ (i : Fin cols.length) : Fact (cols.get i).modulus.Prime := ⟨(frame.2.1 _ (cols.get_mem i)).1⟩
    obtain ⟨a,ha,eqn⟩ := frame.2.2.2.1 (fun i => (t i).val) (fun i => (t i).val_lt)
    refine ⟨(asFibre v).symm ⟨a,ha⟩,funext fun i => ?_⟩
    change (((cols.get i).residues.get a : Nat) : ZMod (cols.get i).modulus) = t i
    rw [eqn,ZMod.natCast_zmod_val]
  law t i := by
    let c := cols.get i
    let _ : Fact c.modulus.Prime := ⟨(cert.choose_spec.2.1 _ (cols.get_mem i)).1⟩
    have rule := cert.choose_spec.2.2.2.2 c (cols.get_mem i) (fun j => asFibre v (t j))
    apply ZMod.val_injective
    change ((c.residues.get (w (fun j => (t j).val)) : Nat) : ZMod c.modulus).val =
      (∑ j, (c.residues.get (t j).val : ZMod c.modulus)).val
    change c.residues.get (w (fun j => (t j).val)) = (∑ j, c.residues.get (t j).val) % c.modulus at rule
    rw [rule,← Nat.cast_sum,ZMod.val_natCast,ZMod.val_natCast,Nat.mod_mod]

theorem decode_minimal (dom : DomainsClosed (fun _ => w) D) (v : Fin n) (cols : ChartData d)
    (cert : ChartExact w (fibre D v) cols) (a b : DomainAt D v) :
    ((decode dom v cols cert).kernel.r a b) ↔ (intersection (domainOp dom v)).r a b := by
  refine ⟨fun equal f => ?_,intersection_le _⟩
  let E := asFibre (D := D) v
  let op := subOp cert.choose
  let g : Coordinate op := ⟨f.p,f.prime,f.read ∘ E.symm,f.onto.comp E.symm.surjective,
    fun t => f.law (fun j => E.symm (t j))⟩
  apply (cert.choose_spec.2.2.1 (E a) (E b)).mp _ g
  apply List.map_congr_left
  intro c hc; obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
  have bounds := (cert.choose_spec.2.1 _ hc).2.2
  have raw := congrArg ZMod.val (congrFun equal i)
  change (((cols.get i).residues.get a.val : Nat) : ZMod (cols.get i).modulus).val =
    (((cols.get i).residues.get b.val : Nat) : ZMod (cols.get i).modulus).val at raw
  rwa [ZMod.val_natCast_of_lt (bounds a.val (E a).property),ZMod.val_natCast_of_lt (bounds b.val (E b).property)] at raw

def columnsAt (atlas : List (Finset (Fin d) × ChartData d)) (D : State n d) (v : Fin n) :=
  (chartLookup atlas (fibre D v)).getD []

theorem lookup_exact (atlas : List (Finset (Fin d) × ChartData d))
    (valid : ∀ F, ((∃ C, chartLookup atlas F = some C) ↔
      F.Nonempty ∧ IsSubuniverse (singleAlg w) (F : Set (Fin d))) ∧
      ∀ C, chartLookup atlas F = some C → ChartExact w F C)
    (dom : DomainsClosed (fun _ => w) D) (live : ∀ v, ∃ a, (v,a) ∈ D) (v : Fin n) :
    ChartExact w (fibre D v) (columnsAt atlas D v) := by
  obtain ⟨a,ha⟩ := live v
  have cl : IsSubuniverse (singleAlg w) (fibre D v : Set (Fin d)) := by
    intro _ x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,dom v _ (fun j => (Finset.mem_filter.mp (hx j)).2)⟩
  obtain ⟨cols,h⟩ := (valid _).1.mpr ⟨⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩,cl⟩
  unfold columnsAt
  change chartLookup atlas (fibre D v) = some cols at h
  rw [h]; exact (valid _).2 _ h

end ZhukCSP.PolyPreprocess
