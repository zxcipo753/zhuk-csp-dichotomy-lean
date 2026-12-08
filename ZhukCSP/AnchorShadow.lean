import ZhukCSP.RectangularIncidences
import ZhukCSP.OptimalAnchorBridge

namespace ZhukCSP

variable {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}

/-- Every tuple in the compatible cover lifts at a specified anchor to
an original row with precisely the same tail, along the least strict
extension of the incidence. The new anchor value lies in the parent domain. -/
theorem RectangularIncidences.shadow_anchor (H : RectangularIncidences net D w)
    (one : OneConsistent net D) (r : J) (i : Fin (net r).arity) (cl : (net r).CompatibleOn D w)
    (irr : IrreducibleCongruence (H.con r ((net r).scope i))) {x : (net r).Local D}
    (hx : x ∈ relationCover (singleAlg (piOp fun j => w ((net r).scope j))) ((net r).typedRows D)) :
    ∃ b, congruenceStar (H.con r ((net r).scope i)) (x i) b ∧
      (net r).splitRow D i b (fun j => x j.val) := by
  let q := net r
  let θ := H.con r (q.scope i)
  let R := q.splitRow D i
  let Q : Set (q.Local D) := {z | ∃ b, congruenceStar θ (z i) b ∧ R b (fun j => z j.val)}
  have closed : IsSubuniverse (singleAlg (piOp fun j => w (q.scope j))) Q := by
    intro s z hz
    choose b star row using hz
    exact ⟨w _ b,(star_strict irr).closed () _ _ star,q.compatible_splitRow i cl () b _ row⟩
  have sub : q.typedRows D ⊆ Q := fun z hz => ⟨_,(star_strict irr).contains _ _ (θ.refl _),(q.split_local i z).mpr hz⟩
  obtain ⟨a,b,ab,miss⟩ := irr
  obtain ⟨t,bt⟩ := splitRow_left_total one r i b
  let z := q.fill i a t
  have zi : z i = a := by simp [z,Table.fill]
  have tail : (fun j : {j : Fin q.arity // j ≠ i} => z j.val) = t := by
    funext j; simp [z,Table.fill,j.property]
  have inz : z ∈ Q := ⟨b,zi ▸ ab,tail.symm ▸ bt⟩
  have out : z ∉ q.typedRows D := by
    intro hold
    exact miss ((H.shared r i a b).mpr ⟨t,hold,bt⟩)
  exact hx Q closed (lt_of_le_of_ne sub (fun eqn => out (eqn.symm ▸ inz)))

/-- If the reduced anchor meets the required incidence class, its representative
can be moved into that domain while fixing the other columns. -/
theorem RectangularIncidences.shadow_anchor_in_box (H : RectangularIncidences net D w)
    (one : OneConsistent net D) (r : J) (i : Fin (net r).arity) (cl : (net r).CompatibleOn D w)
    (irr : IrreducibleCongruence (H.con r ((net r).scope i))) {x : (net r).Local D}
    (hx : x ∈ relationCover (singleAlg (piOp fun j => w ((net r).scope j))) ((net r).typedRows D))
    {B : Set (DomainAt D ((net r).scope i))} (hit : ∀ a, congruenceStar (H.con r ((net r).scope i)) (x i) a →
      ∃ b ∈ B, (H.con r ((net r).scope i)).r b a) :
    ∃ b ∈ B, congruenceStar (H.con r ((net r).scope i)) (x i) b ∧
      (net r).splitRow D i b (fun j => x j.val) := by
  obtain ⟨a,star,row⟩ := H.shadow_anchor one r i cl irr hx
  obtain ⟨b,mem,ba⟩ := hit a star
  obtain ⟨t,bt,at'⟩ := (H.shared r i b a).mp ba
  exact ⟨b,mem,(star_strict irr).stable ((H.con _ _).refl _) ((H.con _ _).symm ba) star,H.rect r i bt at' row⟩

end ZhukCSP
