import ZhukCSP.TwoSideHead

namespace ZhukCSP.StrategyCarrier

variable {A B : StrategyCarrier m}

theorem Span.descend_left (S : Span A B) (F : AffineFlag A (s+1)) (G : AffineFlag B t)
    (ih : Descent m (s+t)) (seed : S.Meets F.before G.before)
    (corners : S.Corners F.chosen G.chosen) : S.Meets F.chosen G.chosen := by
  obtain ⟨C,i,K,E,hi,inj,typed,before,chosen⟩ := F.split
  rw [before] at seed
  rw [chosen] at corners ⊢
  obtain ⟨z,⟨a,ha,ea⟩,hb,c,ec⟩ := S.move_inner (Nat.add_comm s t ▸ ih) E G hi inj typed seed corners
  obtain ⟨u,⟨v,hv,ev⟩,bu⟩ := seed
  obtain ⟨T,edge⟩ := S.restrict_left hi inj typed ⟨u,v,ev.symm⟩
  obtain ⟨p,pl,pr⟩ := (edge v (S.right u)).mpr ⟨u,ev.symm,rfl⟩
  have atT : T.Meets E.before G.before := ⟨p,pl ▸ hv,pr ▸ bu⟩
  have u1 := (edge a (S.ri z)).mpr ⟨S.first z,ea.symm,z.property.1⟩
  have u2 := (edge c (S.ri z)).mpr ⟨S.mid z,ec.symm,rfl⟩
  have u3 := (edge c (S.ro z)).mpr ⟨S.last z,z.property.2.symm.trans ec.symm,rfl⟩
  obtain ⟨q,ql,qr,_,_⟩ := T.fork_of_three u1 u2 u3
  obtain ⟨x,xl,xr⟩ := ih rfl T E G atT ⟨q,ql ▸ ha,qr ▸ hb⟩
  obtain ⟨y,yl,yr⟩ := (edge (T.left x) (T.right x)).mp ⟨x,rfl,rfl⟩
  exact ⟨y,⟨_,xl,yl.symm⟩,yr ▸ xr⟩

/-- Both recursive calls in an affine intermediate step spend one
strict-prefix step. The right-hand case uses the transposed span. -/
theorem two_sided_descent (m N : Nat) : Descent m N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro A B s t e S F G hit corners
    cases s with
    | succ k => exact S.descend_left F G (ih (k+t) (by omega)) hit corners
    | zero =>
      cases t with
      | zero =>
        obtain ⟨z,l,r⟩ := corners
        exact ⟨S.shift z,S.shift_left_mem F.at_zero z l,S.shift_right_mem G.at_zero z r⟩
      | succ k =>
        obtain ⟨x,l,r⟩ := hit
        obtain ⟨y,ry,ly⟩ := S.swap.descend_left G F (ih (k+0) (by omega)) ⟨x,r,l⟩ (S.swap_corners corners)
        exact ⟨y,ly,ry⟩

/-- Lemma 8.27 for finite special-WNU algebras. Each intermediate
embedding can have any of the four types. A single old row at the two
penultimate stages suffices. -/
theorem zhuk_8_27 {R : A → B → Prop} (cl : Compatible (singleAlg A.op) (singleAlg B.op) R)
    (sd : Subdirect R) (F : AffineFlag A s) (G : AffineFlag B t)
    (hit : ∃ a ∈ F.before, ∃ b ∈ G.before, R a b) {a b}
    (ha : a ∈ F.chosen) (hb : b ∈ G.chosen) (corner : ThreeCopy R a b) :
    ∃ x ∈ F.chosen, ∃ y ∈ G.chosen, R x y := by
  let S := Span.ofRelation R cl sd
  obtain ⟨l,hl,r,hr,row⟩ := hit
  obtain ⟨c,d,u,v,w⟩ := corner
  obtain ⟨z,zl,zr,_,_⟩ := S.fork_of_three (Span.ofRelation_edge.mpr u)
    (Span.ofRelation_edge.mpr v) (Span.ofRelation_edge.mpr w)
  obtain ⟨x,hx,hy⟩ := two_sided_descent m (s+t) rfl S F G
    ⟨⟨(l,r),row⟩,hl,hr⟩ ⟨z,zl ▸ ha,zr ▸ hb⟩
  exact ⟨_,hx,_,hy,x.property⟩

end ZhukCSP.StrategyCarrier
