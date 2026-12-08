import ZhukCSP.Bridges

namespace ZhukCSP.Simplified

/-- Bundle the undistinguished coordinates in the middle algebra. Only the
two endpoint projections need to be subdirect and rectangular. -/
structure EndpointRelation (M : Alg S A) (N : Alg S B) (P : Alg S C) where
  row : A → B → C → Prop
  closed : ∀ s x y z, (∀ j, row (x j) (y j) (z j)) → row (M.op s x) (N.op s y) (P.op s z)
  leftOnto : ∀ x, ∃ y z, row x y z
  rightOnto : ∀ z, ∃ x y, row x y z
  leftRect : RectangularAt (fun x (p : B × C) => row x p.1 p.2)
  rightRect : RectangularAt (fun z (p : A × B) => row p.1 p.2 z)

namespace EndpointRelation

variable {M : Alg S A} {N : Alg S B} {P : Alg S C} (R : EndpointRelation M N P)

def leftCon : Congruence M := rectangularCongruence (N := N.prod P)
  (R := fun x (p : B × C) => R.row x p.1 p.2)
  (fun s x p h => R.closed s x (fun i => (p i).1) (fun i => (p i).2) h)
  (fun x => by obtain ⟨y,z,h⟩ := R.leftOnto x; exact ⟨(y,z),h⟩) R.leftRect

def rightCon : Congruence P := rectangularCongruence (N := M.prod N)
  (R := fun z (p : A × B) => R.row p.1 p.2 z)
  (fun s z p h => R.closed s (fun i => (p i).1) (fun i => (p i).2) z h)
  (fun z => by obtain ⟨x,y,h⟩ := R.rightOnto z; exact ⟨(x,y),h⟩) R.rightRect

theorem change_left {a b y c} (e : R.leftCon.r a b) (h : R.row a y c) : R.row b y c := by
  obtain ⟨p,hp,gp⟩ := e
  exact @R.leftRect b a p (y,c) gp hp h

theorem change_right {a y c d} (e : R.rightCon.r c d) (h : R.row a y c) : R.row a y d := by
  obtain ⟨p,hp,gp⟩ := e
  exact @R.rightRect d c p (a,y) gp hp h

/-- Lemma 33, including exact equality of the bridge diagonal with the
binary projection. The common middle tuple ranges over the original rows. -/
theorem zhuk_33 {a a' y c c'} (missing : ¬ R.row a y c) (left : R.row a' y c) (right : R.row a y c') :
    ∃ F : Bridge R.leftCon R.rightCon, ∀ x z, F.rel (x,x) (z,z) ↔ ∃ mid, R.row x mid z := by
  let T (p : A × A) (q : C × C) := ∃ mid, R.row p.1 mid q.1 ∧ R.row p.2 mid q.2
  have detects {p q} (e : T p q) : R.leftCon.r p.1 p.2 ↔ R.rightCon.r q.1 q.2 := by
    obtain ⟨v,h,g⟩ := e
    exact ⟨fun f => ⟨(p.2,v),R.change_left f h,g⟩,fun f => ⟨(v,q.2),R.change_right f h,g⟩⟩
  have off : T (a',a) (c,c') := ⟨y,left,right⟩
  have ne : ¬ R.leftCon.r a' a := fun h => missing (R.change_left h left)
  let F : Bridge R.leftCon R.rightCon := {
    rel := T
    closed := by
      intro s p q h; choose v hv gv using h
      exact ⟨N.op s v,R.closed s _ v _ hv,R.closed s _ v _ gv⟩
    stableL := by rintro _ _ _ h ⟨v,hv,gv⟩; exact ⟨v,R.change_left h.1 hv,R.change_left h.2 gv⟩
    stableR := by rintro _ _ _ h ⟨v,hv,gv⟩; exact ⟨v,R.change_right h.1 hv,R.change_right h.2 gv⟩
    left_dom := by rintro _ _ ⟨⟨v,z⟩,h,g⟩; exact ⟨(z,z),v,h,g⟩
    right_dom := by rintro _ _ ⟨⟨x,v⟩,h,g⟩; exact ⟨(x,x),v,h,g⟩
    strictL := ⟨_,_,off,ne⟩
    strictR := ⟨_,_,off,fun h => ne ((detects off).mpr h)⟩
    detects := detects }
  exact ⟨F,fun _ _ => ⟨fun ⟨v,h,_⟩ => ⟨v,h⟩,fun ⟨v,h⟩ => ⟨v,h,h⟩⟩⟩

end EndpointRelation
end ZhukCSP.Simplified
