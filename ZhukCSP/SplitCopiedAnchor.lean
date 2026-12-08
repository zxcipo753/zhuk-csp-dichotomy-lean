import ZhukCSP.FirstCopiedWeakening
import ZhukCSP.AnchorShadow

namespace ZhukCSP

variable {V A J : Type} [Fintype A] [DecidableEq A] [DecidableEq V]
    {net : J → Table V A} {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    {H : RectangularIncidences net D w} {Ω : Set J}
    {irr : ∀ r v, (net r).mentions v → IrreducibleCongruence (H.con r v)}

/-- Replace one occurrence of the copied anchor by a fresh value. The two
further fresh values are joined to it by the bridge. Setting the Boolean
flag adds the congruence constraint on those two values. -/
structure SplitCopiedAnchor (H : RectangularIncidences net D w) (Ω : Set J)
    (irr : ∀ r v, (net r).mentions v → IrreducibleCongruence (H.con r v)) (E : Domains V A)
    (W : Set Ω) (r : Ω) (i : Fin (net r.val).arity)
    (G : Bridge (H.con r.val ((net r.val).scope i)) (H.con r.val ((net r.val).scope i)))
    (joined : Bool) extends CopiedComponentData H Ω irr E where
  kept : ∀ k : Ω, k ≠ r → k ∉ W → (net k.val).Satisfied copied.values
  weakened : ∀ k : Ω, k ≠ r → k ∈ W → (net k.val).view copied ∈ relationCover
    (singleAlg (piOp fun j => w ((net k.val).scope j))) ((net k.val).typedRows D)
  moved : DomainAt D ((net r.val).scope i)
  leftValue : DomainAt D ((net r.val).scope i)
  rightValue : DomainAt D ((net r.val).scope i)
  fits : moved ∈ domainFiber D E _ ∧ leftValue ∈ domainFiber D E _ ∧ rightValue ∈ domainFiber D E _
  row : (net r.val).splitRow D i moved ((net r.val).tailOf i copied)
  bridge : G.rel (copied ((net r.val).scope i),moved) (leftValue,rightValue)
  link : joined = true → (H.con r.val ((net r.val).scope i)).r leftValue rightValue

variable {W : Set Ω} {r : Ω} {i : Fin (net r.val).arity}
    {G : Bridge (H.con r.val ((net r.val).scope i)) (H.con r.val ((net r.val).scope i))}

/-- With the congruence posted the split formula is equivalent to the
unsplit formula. The reverse implication uses the diagonal of the bridge. -/
theorem split_copied_joined_iff (off : r ∉ W) (refl : ReflexiveBridge G) :
    Nonempty (SplitCopiedAnchor H Ω irr E W r i G true) ↔ Nonempty (CopiedComponentFormula H Ω irr E W) := by
  constructor
  · rintro ⟨z⟩
    refine ⟨⟨z.toCopiedComponentData,?_,fun k h => z.weakened k (fun e => off (e ▸ h)) h⟩⟩
    intro k outside
    by_cases same : k = r
    · subst k
      have related := (G.detects z.bridge).mpr (z.link rfl)
      obtain ⟨t,a,b⟩ := (H.shared r.val i _ _).mp related
      exact ((net r.val).splitRow_iff i z.copied).mp (H.rect r.val i a b z.row)
    · exact z.kept k same outside
  · rintro ⟨z⟩
    let a := z.copied ((net r.val).scope i)
    have ha := z.fitsCopied ((net r.val).scope i)
    exact ⟨⟨z.toCopiedComponentData,fun k _ => z.copiedRows k,fun k _ => z.shadowRows k,
      a,a,a,⟨ha,ha,ha⟩,((net r.val).splitRow_iff i z.copied).mpr (z.copiedRows r off),
      refl _,fun _ => (H.con _ _).refl _⟩⟩

/-- Deleting the congruence restores feasibility when the star classes of
the witnessed covered row have representatives in the reduced anchor. -/
theorem split_copied_after_delete (z : CopiedComponentFormula H Ω irr E (insert r W))
    (one : OneConsistent net D) (cl : (net r.val).CompatibleOn D w)
    (diag : ∀ a b, congruenceStar (H.con r.val ((net r.val).scope i)) a b → G.rel (a,b) (a,b))
    (hit : ∀ a, congruenceStar (H.con r.val ((net r.val).scope i)) (z.copied ((net r.val).scope i)) a →
      ∃ b ∈ domainFiber D E ((net r.val).scope i), (H.con r.val ((net r.val).scope i)).r b a) :
    Nonempty (SplitCopiedAnchor H Ω irr E W r i G false) := by
  classical
  obtain ⟨b,hb,star,row⟩ := H.shadow_anchor_in_box one r.val i cl (irr r.val _ ⟨i,rfl⟩)
    (z.shadowRows r (Set.mem_insert ..)) hit
  let a := z.copied ((net r.val).scope i)
  exact ⟨⟨z.toCopiedComponentData,
    fun k ne off => z.copiedRows k (fun h => (Set.mem_insert_iff.mp h).elim ne off),
    fun k _ h => z.shadowRows k (Set.mem_insert_of_mem _ h),b,a,b,⟨hb,z.fitsCopied _,hb⟩,
    row,diag _ _ star,fun h => Bool.noConfusion h⟩⟩

end ZhukCSP
