import ZhukCSP.RectangularIncidences
import ZhukCSP.CrucialConstraints

namespace ZhukCSP.Simplified

variable {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) k}
    (H : RectangularIncidences net D w) {r : J}

theorem incidence_of_equal_tail {i : Fin (net r).arity} {x y : (net r).Local D}
    (hx : x ∈ (net r).typedRows D) (hy : y ∈ (net r).typedRows D) (agree : ∀ j, j ≠ i → x j = y j) :
    (H.con r ((net r).scope i)).r (x i) (y i) := by
  apply (H.shared r i _ _).mpr
  have e : (fun j : {l // l ≠ i} => x j.val) = (fun j : {l // l ≠ i} => y j.val) :=
    funext fun j => agree _ j.property
  exact ⟨_,((net r).split_local i x).mpr hx,e.symm ▸ ((net r).split_local i y).mpr hy⟩

theorem update_incidence {i : Fin (net r).arity} {x : (net r).Local D} (hx : x ∈ (net r).typedRows D)
    {a : DomainAt D ((net r).scope i)} (e : (H.con r ((net r).scope i)).r (x i) a) :
    Function.update x i a ∈ (net r).typedRows D := by
  apply H.replace_one r i hx
  · rw [Function.update_self]; exact (H.con r _).symm e
  · exact fun j ne => Function.update_of_ne ne ..

def forgetColumn (q : Table V A) (D : Domains V A) (i : Fin q.arity) : Set (q.Local D) :=
  {z | ∃ x ∈ q.typedRows D, ∀ l, l ≠ i → x l = z l}

theorem forgetColumn_closed {q : Table V A} (cl : q.CompatibleOn D w) (i : Fin q.arity) :
    IsSubuniverse (singleAlg (piOp fun l => w (q.scope l))) (forgetColumn q D i) := by
  intro s x hx; choose y hy eqn using hx
  exact ⟨piOp (fun l => w (q.scope l)) y,cl _ hy,fun l ne => congrArg _ (funext fun j => eqn j l ne)⟩

theorem forgetColumn_strict (one : OneConsistent net D) (i : Fin (net r).arity)
    (proper : ∃ a b, ¬ (H.con r ((net r).scope i)).r a b) : (net r).typedRows D ⊂ forgetColumn (net r) D i := by
  classical
  obtain ⟨a,b,ne⟩ := proper
  obtain ⟨t,ht,he⟩ := one _ a.property r i rfl
  let x (l) : DomainAt D ((net r).scope l) := ⟨t l,ht.2.1 l⟩
  let z := Function.update x i b
  have hx : x ∈ (net r).typedRows D := ht.1
  have agree (l) (n : l ≠ i) : x l = z l := (Function.update_of_ne n ..).symm
  refine Set.ssubset_iff_exists.mpr ⟨fun y h => ⟨y,h,fun _ _ => rfl⟩,z,⟨x,hx,agree⟩,fun hz => ne ?_⟩
  have h := incidence_of_equal_tail H hx hz agree
  exact (show x i = a from Subtype.ext he) ▸ (show z i = b from Function.update_self ..) ▸ h

/-- A single missing tuple satisfying all proper compatible weakenings
has repairs at every essential incidence, simultaneously anchored at that tuple. -/
theorem critical_punctures (one : OneConsistent net D) (cl : (net r).CompatibleOn D w)
    (proper : ∀ i, ∃ a b, ¬ (H.con r ((net r).scope i)).r a b)
    {z : (net r).Local D} (all : z ∈ relationCover (singleAlg (piOp fun l => w ((net r).scope l))) ((net r).typedRows D)) :
    ∀ i, ∃ x ∈ (net r).typedRows D, ∀ l, l ≠ i → x l = z l := fun i =>
  all _ (forgetColumn_closed cl i) (forgetColumn_strict H one i (proper i))

/-- Lemma 32 on an actual rectangular crucial row with an essential
coordinate. The reduced witness satisfies all proper compatible weakenings. -/
theorem crucial_incidence_irreducible (one : OneConsistent net D) (cl : (net r).CompatibleOn D w)
    {C : V → Set A} {i} (crucial : HitsAllWeakenings net D w C r i)
    (bad : ¬ ∃ s, NetworkSolution net (restrictDomains D C) s)
    (essential : ∃ a b, ¬ Shared ((net r).splitRow D i) a b) :
    IrreducibleCongruence (rectangularCongruence ((net r).compatible_splitRow i cl)
      (splitRow_left_total one r i) (H.rect r i)) :=
  critical_rectangular_irreducible _ _ _ essential (critical_of_crucial_table r i crucial bad)

end ZhukCSP.Simplified
