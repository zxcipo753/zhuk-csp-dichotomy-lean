import ZhukCSP.StrategySpans

namespace ZhukCSP.StrategyCarrier

variable {X Y A B : StrategyCarrier m}

theorem Hom.map_heap {f : X → Y} (h : Hom X Y f) (a b c : X) :
    f (heapMinor X.op a b c) = heapMinor Y.op (f a) (f b) (f c) := by
  apply (h () _).trans
  apply congrArg Y.op
  funext j; refine Fin.cases rfl (fun k => ?_) j; exact Fin.cases rfl (fun _ => rfl) k

theorem heap_same (X : StrategyCarrier m) (x : X) : heapMinor X.op x x x = x := by
  apply Eq.trans _ (X.special.1.2.1 x)
  apply congrArg X.op
  funext j; refine Fin.cases rfl (fun k => ?_) j; exact Fin.cases rfl (fun _ => rfl) k

namespace Span

variable (S : Span A B)

/-- Join the two outer coordinates of one fork to the two inner
coordinates of another by a first and a last row. -/
def cross (p q : S.fork) := S.edge (S.lo p) (S.ri q) ∧ S.edge (S.li q) (S.ro p)

theorem cross_refl (p : S.fork) : S.cross p p :=
  ⟨⟨S.first p,rfl,p.property.1⟩,⟨S.last p,p.property.2.symm,rfl⟩⟩

theorem cross_closed : Compatible (singleAlg S.fork.op) (singleAlg S.fork.op) S.cross := by
  intro s x y h
  change S.edge (S.lo _) (S.ri _) ∧ S.edge (S.li _) (S.ro _)
  rw [S.lo_good.hom s x,S.ri_good.hom s y,S.li_good.hom s y,S.ro_good.hom s x]
  exact ⟨S.edge_closed s _ _ (fun i => (h i).1),S.edge_closed s _ _ (fun i => (h i).2)⟩

theorem cross_fork {p q} (h : S.cross p q) : ∃ z : S.fork,
    S.lo z = S.lo p ∧ S.ro z = S.ro p ∧ S.li z = S.li q ∧ S.ri z = S.ri q :=
  S.fork_of_three h.1 ⟨S.mid q,rfl,rfl⟩ h.2

def shift (z : S.fork) := heapMinor S.row.op (S.first z) (S.mid z) (S.last z)

theorem shift_left (z : S.fork) :
    S.left (S.shift z) = heapMinor A.op (S.lo z) (S.li z) (S.li z) := by
  exact (S.leftMap.hom.map_heap ..).trans (congrArg (heapMinor A.op _ _) z.property.2.symm)

theorem shift_right (z : S.fork) :
    S.right (S.shift z) = heapMinor B.op (S.ri z) (S.ri z) (S.ro z) := by
  exact (S.rightMap.hom.map_heap ..).trans (congrArg (fun d => heapMinor B.op d _ _) z.property.1)

/-- The shifted diagonal and the original fork are joined, even when
their inner coordinates belong to different affine fibers. -/
theorem shift_cross (z : S.fork) : S.cross (S.diag (S.shift z)) z := by
  constructor
  · refine ⟨heapMinor S.row.op (S.first z) (S.mid z) (S.mid z),?_,?_⟩
    · exact (S.leftMap.hom.map_heap ..).trans (S.shift_left z).symm
    · exact (S.rightMap.hom.map_heap ..).trans
        ((congrArg (fun d => heapMinor B.op d _ _) z.property.1).trans (heap_same B _))
  · refine ⟨heapMinor S.row.op (S.mid z) (S.mid z) (S.last z),?_,?_⟩
    · exact (S.leftMap.hom.map_heap ..).trans
        ((congrArg (heapMinor A.op _ _) z.property.2.symm).trans (heap_same A _))
    · exact (S.rightMap.hom.map_heap ..).trans (S.shift_right z).symm

theorem shift_left_mem {U : Set A} (lin : SumFiber A.op U) (z : S.fork) (h : S.lo z ∈ U) :
    S.left (S.shift z) ∈ U := by
  obtain ⟨G,_,hi,f,c,hf,eqn⟩ := lin
  apply (eqn _).mpr; rw [S.shift_left,sum_label_heap hi hf,sub_add_cancel]; exact (eqn _).mp h

theorem shift_right_mem {V : Set B} (lin : SumFiber B.op V) (z : S.fork) (h : S.ro z ∈ V) :
    S.right (S.shift z) ∈ V := by
  obtain ⟨G,_,hi,f,c,hf,eqn⟩ := lin
  apply (eqn _).mpr; rw [S.shift_right,sum_label_heap hi hf,sub_self,zero_add]; exact (eqn _).mp h

end Span
end ZhukCSP.StrategyCarrier
