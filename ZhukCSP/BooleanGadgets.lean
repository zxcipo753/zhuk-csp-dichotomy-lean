import ZhukCSP.Absorption
import ZhukCSP.Interpretation
import ZhukCSP.Examples
import Mathlib.Tactic.DeriveFintype

namespace ZhukCSP

def oneThreeSig : Signature := ⟨Unit,fun _ => 3⟩
def oneThreeTemplate : Template oneThreeSig Bool := ⟨fun _ => oneInThree⟩
def clauseSig : Signature := ⟨Tuple Bool 3,fun _ => 3⟩
def clauseTemplate : Template clauseSig Bool := ⟨threeSATClause⟩

/-- One false pin, a complement for each input, one selected literal, and three slack bits.
All constraints, including the pin, use the positive exact-one relation. -/
inductive GateVar
  | zero | one | opposite (i : Fin 3) | select (i : Fin 3) | slack (i : Fin 3)
  deriving DecidableEq, Fintype

inductive GateRow
  | pin | chooseOne | negate (i : Fin 3) | imply (i : Fin 3)
  deriving DecidableEq, Fintype

def clauseGadget (bad : Tuple Bool 3) : PP oneThreeSig (Fin 3) :=
  { Aux := GateVar
    body := { Row := GateRow
              atom := fun row => .rel () (match row with
                | .pin => ![.inr .zero,.inr .zero,.inr .one]
                | .chooseOne => fun i => .inr (.select i)
                | .negate i => ![.inl i,.inr (.opposite i),.inr .zero]
                | .imply i => ![.inr (.select i),
                    if bad i then .inl i else .inr (.opposite i),.inr (.slack i)]) } }

private theorem exactOne_select {x : Tuple Bool 3} (h : oneInThree x) : ∃ i, x i = true := by
  by_contra! hn
  have he : x = fun _ => false := funext (fun i => by simpa using hn i)
  subst x; contradiction

theorem clauseGadget_correct (bad x : Tuple Bool 3) :
    (clauseGadget bad).Holds oneThreeTemplate x ↔ threeSATClause bad x := by
  constructor
  · rintro ⟨w,hw⟩
    have pin := hw GateRow.pin
    change (w .zero).toNat + (w .zero).toNat + (w .one).toNat = 1 at pin
    have hz : w .zero = false := by
      cases he : w .zero <;> simp_all [Bool.toNat]
      omega
    obtain ⟨i,hi⟩ := exactOne_select (x := fun j => w (.select j)) (hw GateRow.chooseOne)
    refine ⟨i,?_⟩
    have neg := hw (GateRow.negate i)
    have imp := hw (GateRow.imply i)
    change (x i).toNat + (w (.opposite i)).toNat + (w .zero).toNat = 1 at neg
    change (w (.select i)).toNat +
      (Sum.elim x w (if bad i then .inl i else .inr (.opposite i))).toNat +
      (w (.slack i)).toNat = 1 at imp
    rw [hi] at imp
    rw [hz] at neg
    have e : (Sum.elim x w (if bad i then .inl i else .inr (.opposite i))) =
        (if bad i then x i else w (.opposite i)) := by split <;> rfl
    rw [e] at imp
    have logic : ∀ b y z v : Bool, y.toNat + z.toNat + 0 = 1 →
        1 + (if b then y else z).toNat + v.toNat = 1 → y ≠ b := by decide
    exact logic _ _ _ _ neg imp
  · rintro ⟨j,hj⟩
    let w : GateVar → Bool
      | .zero => false
      | .one => true
      | .opposite i => !(x i)
      | .select i => decide (i = j)
      | .slack i => decide (i ≠ j ∧ x i ≠ bad i)
    refine ⟨w,?_⟩
    rintro (_ | _ | i | i)
    · rfl
    · change oneInThree (fun i => decide (i = j))
      unfold oneInThree; fin_cases j <;> decide
    · change (x i).toNat + (!(x i)).toNat + 0 = 1
      cases x i <;> decide
    · change (decide (i = j)).toNat +
        (Sum.elim x w (if bad i then .inl i else .inr (.opposite i))).toNat +
        (decide (i ≠ j ∧ x i ≠ bad i)).toNat = 1
      by_cases e : i = j
      · subst i; cases hx : x j <;> cases hb : bad j <;> simp_all [w]
      · cases hx : x i <;> cases hb : bad i <;> simp [w,hx,e]

theorem threeSAT_to_oneInThree [Fintype V] (I : Instance clauseSig V) :
    Solvable oneThreeTemplate (flatten (fun j => expandRow clauseGadget (I.atom j))) ↔
      Solvable clauseTemplate I :=
  pp_expansion_correct _ _ clauseGadget clauseGadget_correct I

theorem majority_binary_projection (t : Term (oneOpSig 3) (Fin 2)) :
    ∃ i, ∀ x, t.eval (singleAlg majority) x = x i := by
  induction t with
  | var i => exact ⟨i,fun _ => rfl⟩
  | app s ts ih =>
    choose f hf using ih
    have votes : ∀ g : Fin 3 → Fin 2, ∃ j, ∀ x : Fin 2 → Bool, majority (x ∘ g) = x j := by decide
    obtain ⟨j,hj⟩ := votes f
    exact ⟨j, fun x => (congrArg majority (funext (fun i => hf i x))).trans (hj x)⟩

theorem majority_no_proper_binary_absorption (U : Set Bool) (h : BinaryAbsorbs (singleAlg majority) U)
    (hne : U.Nonempty) : U = Set.univ := by
  obtain ⟨_,_,_,_,t,ht⟩ := h
  obtain ⟨i,hi⟩ := majority_binary_projection t
  obtain ⟨b,hb⟩ := hne
  apply Set.eq_univ_iff_forall.mpr
  intro a
  have hmem := ht (spike i b a) i (fun _ => Set.mem_univ _)
    (fun j hj => by simpa [spike,hj] using hb)
  simpa [hi,spike] using hmem

def nandRel (a b : Bool) := ¬ (a = true ∧ b = true)

theorem majority_linked_proper : Compatible (singleAlg majority) (singleAlg majority) nandRel ∧
    Subdirect nandRel ∧ Linked nandRel ∧ ¬ ∀ a b, nandRel a b := by
  refine ⟨?_,?_,?_,fun h => h true true ⟨rfl,rfl⟩⟩
  · intro s
    change ∀ x y : Fin 3 → Bool, (∀ i, nandRel (x i) (y i)) → nandRel (majority x) (majority y)
    unfold nandRel; decide
  · exact ⟨fun _ => ⟨false,by simp [nandRel]⟩,fun _ => ⟨false,by simp [nandRel]⟩⟩
  · intro a c
    exact Relation.ReflTransGen.single ⟨false,by simp [nandRel],by simp [nandRel]⟩

theorem majority_false_center : IsCentral majority {false} := by
  have h : SpecialWNU majority := by
    unfold SpecialWNU; exact ⟨majority_wnu,by decide⟩
  refine ⟨h,Bool,inferInstance,inferInstance,majority,nandRel,h,
    majority_linked_proper.2.1,majority_linked_proper.1,majority_no_proper_binary_absorption,?_⟩
  intro a; cases a <;> simp [nandRel]

end ZhukCSP
