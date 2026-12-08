import ZhukCSP.CriticalCoordinateRepairs
import ZhukCSP.ConnectedIncidencePaths

namespace ZhukCSP.Simplified

variable {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) (m+2)}
    (H : RectangularIncidences net D w) {r : J}

def rowPairs (q : Table V A) (D : Domains V A) (i j : Fin q.arity)
    (p : DomainAt D (q.scope i) × DomainAt D (q.scope i)) (s : DomainAt D (q.scope j) × DomainAt D (q.scope j)) :=
  ∃ x ∈ q.typedRows D, ∃ y ∈ q.typedRows D, (x i,y i) = p ∧ (x j,y j) = s ∧ ∀ l, l ≠ i → l ≠ j → x l = y l

theorem pairs_detect {i j : Fin (net r).arity} (ij : i ≠ j) {p s}
    (h : rowPairs (net r) D i j p s) (same : (H.con r ((net r).scope i)).r p.1 p.2) :
    (H.con r ((net r).scope j)).r s.1 s.2 := by
  obtain ⟨x,hx,y,hy,rfl,rfl,agree⟩ := h
  let z := Function.update x i (y i)
  have hz := update_incidence H hx same
  have tail (l) (lj : l ≠ j) : z l = y l := by
    by_cases li : l = i
    · subst l; exact Function.update_self ..
    · exact (Function.update_of_ne li ..).trans (agree l li lj)
  exact (show z j = x j from Function.update_of_ne ij.symm ..) ▸ incidence_of_equal_tail H hz hy tail

theorem pairs_flip {q : Table V A} {i j p s} (h : rowPairs q D i j p s) : rowPairs q D j i s p := by
  obtain ⟨x,hx,y,hy,ep,es,e⟩ := h
  exact ⟨x,hx,y,hy,es,ep,fun l a b => e l b a⟩

theorem pairs_stable {i j : Fin (net r).arity} (ij : i ≠ j) {p p' s}
    (eqn : PairRelated (H.con r ((net r).scope i)) p p') (h : rowPairs (net r) D i j p s) :
    rowPairs (net r) D i j p' s := by
  obtain ⟨x,hx,y,hy,rfl,rfl,e⟩ := h
  exact ⟨_,update_incidence H hx eqn.1,_,update_incidence H hy eqn.2,
    Prod.ext (Function.update_self ..) (Function.update_self ..),
    Prod.ext (Function.update_of_ne ij.symm ..) (Function.update_of_ne ij.symm ..),
    fun l li lj => (Function.update_of_ne li ..).trans ((e l li lj).trans (Function.update_of_ne li ..).symm)⟩

theorem pairs_domain (one : OneConsistent net D) {i j : Fin (net r).arity} (ij : i ≠ j)
    (a b : DomainAt D ((net r).scope i)) (eqn : (H.con r ((net r).scope i)).r a b) :
    ∃ p, rowPairs (net r) D i j (a,b) p := by
  obtain ⟨t,ht,e⟩ := one _ a.property r i rfl
  let x (l) : DomainAt D ((net r).scope l) := ⟨t l,ht.2.1 l⟩
  have ei : x i = a := Subtype.ext e
  have hx : x ∈ (net r).typedRows D := ht.1
  exact ⟨(x j,x j),x,hx,_,update_incidence H hx (ei.symm ▸ eqn),Prod.ext ei (Function.update_self ..),
    Prod.ext rfl (Function.update_of_ne ij.symm ..),fun l n _ => (Function.update_of_ne n ..).symm⟩

/-- Lemma 33 on literal columns of a table. A missing tuple repaired at
both endpoints supplies an off-congruence pair in the bridge. -/
theorem bridge_from_punctures (one : OneConsistent net D) (cl : (net r).CompatibleOn D w)
    {i j : Fin (net r).arity} (ij : i ≠ j) {z : (net r).Local D} (miss : z ∉ (net r).typedRows D)
    (left : z ∈ forgetColumn (net r) D i) (right : z ∈ forgetColumn (net r) D j) :
    ∃ F : Bridge (H.con r ((net r).scope i)) (H.con r ((net r).scope j)), ∀ t (ht : (net r).Valid D t),
      F.rel (⟨t i,ht.2.1 i⟩,⟨t i,ht.2.1 i⟩) (⟨t j,ht.2.1 j⟩,⟨t j,ht.2.1 j⟩) := by
  obtain ⟨x,hx,ex⟩ := left; obtain ⟨y,hy,ey⟩ := right
  let p := (x i,y i); let s := (x j,y j)
  have off : rowPairs (net r) D i j p s := ⟨x,hx,y,hy,rfl,rfl,fun l li lj => (ex l li).trans (ey l lj).symm⟩
  have ne : ¬ (H.con r ((net r).scope i)).r p.1 p.2 :=
    fun e => miss (H.replace_one r i hx ((ey i ij) ▸ (H.con r _).symm e) (fun l n => (ex l n).symm))
  let F : Bridge (H.con r ((net r).scope i)) (H.con r ((net r).scope j)) := {
    rel := rowPairs (net r) D i j
    closed := by
      intro _ a b hab; choose x hx y hy ha hb agree using hab
      let u := piOp (fun l => w ((net r).scope l))
      refine ⟨u x,cl _ hx,u y,cl _ hy,?_,?_,fun l li lj => congrArg _ (funext (fun k => agree k l li lj))⟩
      · exact Prod.ext (congrArg (w ((net r).scope i)) (funext fun k => congrArg Prod.fst (ha k)))
          (congrArg (w ((net r).scope i)) (funext fun k => congrArg Prod.snd (ha k)))
      · exact Prod.ext (congrArg (w ((net r).scope j)) (funext fun k => congrArg Prod.fst (hb k)))
          (congrArg (w ((net r).scope j)) (funext fun k => congrArg Prod.snd (hb k)))
    stableL := pairs_stable H ij
    stableR := fun e h => pairs_flip (pairs_stable H ij.symm e (pairs_flip h))
    left_dom := pairs_domain H one ij
    right_dom := fun a b e => (pairs_domain H one ij.symm a b e).imp fun _ h => pairs_flip h
    strictL := ⟨p,s,off,ne⟩
    strictR := ⟨p,s,off,fun e => ne (pairs_detect H ij.symm (pairs_flip off) e)⟩
    detects := fun h => ⟨pairs_detect H ij h,pairs_detect H ij.symm (pairs_flip h)⟩ }
  refine ⟨F,fun t ht => ?_⟩
  let d (l) : DomainAt D ((net r).scope l) := ⟨t l,ht.2.1 l⟩
  exact ⟨d,ht.1,d,ht.1,rfl,rfl,fun _ _ _ => rfl⟩

/-- Connected crucial instances have the internal bridges used in 34.
The hypothesis on each row is precisely a tuple outside it satisfying all
its strict compatible weakenings. -/
theorem internal_of_critical (one : OneConsistent net D) (cl : ∀ r, (net r).CompatibleOn D w)
    (conn : ConnectedIncidences H) (critical : ∀ r, ∃ z ∈ relationCover
      (singleAlg (piOp fun l => w ((net r).scope l))) ((net r).typedRows D), z ∉ (net r).typedRows D) :
    InternalBridges H := by
  intro r i j
  have pr (l : Fin (net r).arity) := (conn.1 r _ ⟨l,rfl⟩)
  by_cases ij : i = j
  · subst j; obtain ⟨a,b,_,e⟩ := pr i
    exact ⟨Bridge.identity _ ⟨a,b,e⟩,fun _ _ => ⟨(H.con r _).refl _,(H.con r _).refl _⟩⟩
  obtain ⟨z,all,miss⟩ := critical r
  have fix := critical_punctures H one (cl r) (fun l => by obtain ⟨a,b,_,ne⟩ := pr l; exact ⟨a,b,ne⟩) all
  exact bridge_from_punctures H one (cl r) ij miss (fix i) (fix j)

end ZhukCSP.Simplified
