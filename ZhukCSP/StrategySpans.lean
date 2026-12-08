import ZhukCSP.StrategyFlagIntersection

namespace ZhukCSP.StrategyCarrier

/-- Rows with their two coordinate maps. The maps can contain typed
restrictions as well as surjective projections. -/
structure Span (A B : StrategyCarrier m) where
  row : StrategyCarrier m
  left : row → A
  right : row → B
  leftMap : Admissible left
  rightMap : Admissible right

namespace Span

variable {A B : StrategyCarrier m} (S : Span A B)

def edge (a : A) (b : B) := ∃ x : S.row, S.left x = a ∧ S.right x = b
def Meets (U : Set A) (V : Set B) := ∃ x : S.row, S.left x ∈ U ∧ S.right x ∈ V

theorem edge_closed : Compatible (singleAlg A.op) (singleAlg B.op) S.edge := by
  intro s x y h
  choose z l r using h
  exact ⟨S.row.op z,(S.leftMap.hom s z).trans (congrArg A.op (funext l)),
    (S.rightMap.hom s z).trans (congrArg B.op (funext r))⟩

noncomputable def ofRelation (R : A → B → Prop) (cl : Compatible (singleAlg A.op) (singleAlg B.op) R)
    (sd : Subdirect R) : Span A B := by
  let D := (A.prod B).sub {p | R p.1 p.2} (fun s x h => cl s _ _ h)
  exact ⟨D,fun x => x.val.1,fun x => x.val.2,
    .onto (fun _ _ => rfl) (fun a => by obtain ⟨b,h⟩ := sd.1 a; exact ⟨⟨(a,b),h⟩,rfl⟩),
    .onto (fun _ _ => rfl) (fun b => by obtain ⟨a,h⟩ := sd.2 b; exact ⟨⟨(a,b),h⟩,rfl⟩)⟩

theorem ofRelation_edge {R : A → B → Prop} {cl sd} {a b} :
    (ofRelation R cl sd).edge a b ↔ R a b := by
  exact ⟨fun ⟨x,e,f⟩ => e ▸ f ▸ x.property,fun h => ⟨⟨(a,b),h⟩,rfl,rfl⟩⟩

abbrev rows := S.row.prod (S.row.prod S.row)

def joined (z : S.rows) := S.right z.1 = S.right z.2.1 ∧ S.left z.2.1 = S.left z.2.2

theorem joined_closed : IsSubuniverse (singleAlg S.rows.op) {z | S.joined z} := by
  intro s x hx
  exact ⟨(S.rightMap.hom s _).trans ((congrArg B.op (funext fun j => (hx j).1)).trans
    (S.rightMap.hom s _).symm),(S.leftMap.hom s _).trans
    ((congrArg A.op (funext fun j => (hx j).2)).trans (S.leftMap.hom s _).symm)⟩

noncomputable abbrev fork := S.rows.sub {z | S.joined z} S.joined_closed

def diag (x : S.row) : S.fork := ⟨(x,x,x),rfl,rfl⟩
abbrev first (z : S.fork) := z.val.1
abbrev mid (z : S.fork) := z.val.2.1
abbrev last (z : S.fork) := z.val.2.2
abbrev lo (z : S.fork) := S.left (S.first z)
abbrev ro (z : S.fork) := S.right (S.last z)
abbrev li (z : S.fork) := S.left (S.mid z)
abbrev ri (z : S.fork) := S.right (S.mid z)

theorem lo_good : Admissible S.lo := .comp S.leftMap
  (.onto (fun _ _ => rfl : Hom S.fork S.row S.first) (fun x => ⟨S.diag x,rfl⟩))
theorem li_good : Admissible S.li := .comp S.leftMap
  (.onto (fun _ _ => rfl : Hom S.fork S.row S.mid) (fun x => ⟨S.diag x,rfl⟩))
theorem ro_good : Admissible S.ro := .comp S.rightMap
  (.onto (fun _ _ => rfl : Hom S.fork S.row S.last) (fun x => ⟨S.diag x,rfl⟩))
theorem ri_good : Admissible S.ri := .comp S.rightMap
  (.onto (fun _ _ => rfl : Hom S.fork S.row S.mid) (fun x => ⟨S.diag x,rfl⟩))

def Corners (U : Set A) (V : Set B) := ∃ z : S.fork, S.lo z ∈ U ∧ S.ro z ∈ V

theorem fork_of_three {a b c d} (u : S.edge a d) (v : S.edge c d) (w : S.edge c b) :
    ∃ z : S.fork, S.lo z = a ∧ S.ro z = b ∧ S.li z = c ∧ S.ri z = d := by
  obtain ⟨x,hx,kx⟩ := u
  obtain ⟨y,hy,ky⟩ := v
  obtain ⟨z,hz,kz⟩ := w
  exact ⟨⟨(x,y,z),kx.trans ky.symm,hy.trans hz.symm⟩,hx,kz,hy,ky⟩

def swap : Span B A := ⟨S.row,S.right,S.left,S.rightMap,S.leftMap⟩

theorem swap_corners {U V} (h : S.Corners U V) : S.swap.Corners V U := by
  obtain ⟨z,h,k⟩ := h
  exact ⟨⟨(S.last z,S.mid z,S.first z),z.property.2.symm,z.property.1.symm⟩,k,h⟩

end Span
end ZhukCSP.StrategyCarrier
