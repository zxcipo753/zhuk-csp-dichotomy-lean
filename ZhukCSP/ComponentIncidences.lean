import ZhukCSP.RectangularShadow
import ZhukCSP.WalkAlgebra

namespace ZhukCSP

theorem Table.pairImage_flip (q : Table V A) (D : Domains V A) (i j : Fin q.arity) :
    (fun b a => q.pairImage D i j a b) = q.pairImage D j i := by
  funext b a; apply propext
  exact ⟨fun ⟨z,h,hi,hj⟩ => ⟨z,h,hj,hi⟩,fun ⟨z,h,hj,hi⟩ => ⟨z,h,hi,hj⟩⟩

/-- A pair in a projection gives a single step in the component, including
the value at each endpoint. The variables of a table scope are distinct. -/
theorem connected_of_pairImage {net : J → Table V A} {D : Domains V A} (r : J)
    (inj : Function.Injective (net r).scope) (i j : Fin (net r).arity) {a b}
    (pair : (net r).pairImage D i j a b) :
    ConnectedValues net D ((net r).scope i,a.val) ((net r).scope j,b.val) := by
  obtain ⟨z,hz,rfl,rfl⟩ := pair
  exact ⟨.step r i j (.nil _),fun l => (z l).val,
    ⟨hz,fun l => (z l).property,fun l n e => congrArg (fun k => (z k).val) (inj e)⟩,
    ⟨rfl,(z i).property⟩,rfl⟩

variable {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (H : RectangularIncidences net D w) {Ω : Set J} (r : Ω)

theorem pairImage_incidence {i j : Fin (net r.val).arity} (ne : j ≠ i)
    (inj : Function.Injective (net r.val).scope)
    (link : ∀ a b : DomainAt D ((net r.val).scope i),
      ConnectedValues (fun k : Ω => net k.val) D ((net r.val).scope i,a.val) ((net r.val).scope i,b.val) →
        (H.con r.val ((net r.val).scope i)).r a b) :
    Shared ((net r.val).pairImage D i j) = (H.con r.val ((net r.val).scope i)).r := by
  funext a b; apply propext
  constructor
  · rintro ⟨c,ac,bc⟩
    obtain ⟨p,hp⟩ := connected_of_pairImage (net := fun k : Ω => net k.val) r inj i j bc
    exact link a b (connectedValues_trans
      (connected_of_pairImage (net := fun k : Ω => net k.val) r inj i j ac) ⟨p.reverse,p.connects_reverse hp⟩)
  · intro e
    obtain ⟨tail,ha,hb⟩ := (H.shared r.val i a b).mp e
    exact ⟨tail ⟨j,ne⟩,⟨(net r.val).fill i a tail,ha,by simp [Table.fill],by simp [Table.fill,ne]⟩,
      (net r.val).fill i b tail,hb,by simp [Table.fill],by simp [Table.fill,ne]⟩

/-- If the component link at a column coincides with its table incidence,
every binary projection involving that column is rectangular. -/
theorem pairImage_rectangular {i j : Fin (net r.val).arity} (ne : j ≠ i)
    (eqn : Shared ((net r.val).pairImage D i j) = (H.con r.val ((net r.val).scope i)).r) :
    RectangularAt ((net r.val).pairImage D i j) := by
  classical
  intro a b c d ac bc bd
  obtain ⟨z,hz,zb,zd⟩ := bd
  let y := Function.update z i a
  have yi : y i = a := Function.update_self ..
  have yj : y j = z j := Function.update_of_ne ne ..
  have rel : (H.con r.val ((net r.val).scope i)).r a b := eqn ▸ (show Shared _ a b from ⟨c,ac,bc⟩)
  exact ⟨y,H.replace_one r.val i hz (yi.symm ▸ zb.symm ▸ rel) (fun n hn => Function.update_of_ne hn ..),
    yi,yj.trans zd⟩

end ZhukCSP
