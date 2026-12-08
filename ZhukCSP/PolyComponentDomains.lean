import ZhukCSP.PolyLinearPins
import ZhukCSP.WalkAlgebra

namespace ZhukCSP.PolySolve

open Search PolyLaws PolyLaws.Parameters PolyComponents PolyCheckTuple PolyCoordinate
variable {w : Op (Fin d) (m+2)} {D : State n d} {P : Parameters w D}

theorem coordinate_mask_closed (L : Layout P) (hp : scalarOK P) (mask : Mask n d) (used : UsesMask L.scalar mask) :
    DomainsClosed (fun _ => w) (pinned D mask) := by
  rcases used with rfl | ⟨i,I,y,rfl⟩
  · simpa [pinned] using P.closed
  · intro v a ha
    have dom j := (Finset.mem_filter.mp (ha j)).1
    refine Finset.mem_filter.mpr ⟨P.closed v _ dom,decide_eq_true ?_⟩
    intro j hj matchV
    change (L.address i j).1 = v at matchV
    subst v
    let z (k : Fin (m+2)) : DomainAt D (L.address i j).1 := ⟨a k,dom k⟩
    have eqn k : (L.scalar i j).read (a k) = y j := by
      have yes := (Finset.mem_filter.mp (ha k)).2
      exact of_decide_eq_true yes j hj rfl
    have value k := (L.scalar_read i j (dom k)).symm.trans (eqn k)
    rw [L.scalar_read i j (P.closed _ _ dom)]
    change (ZMod.ringEquivCongr _) ((P.chart _).read (domainOp P.closed _ z) _) = _
    rw [(P.chart _).law,map_sum]
    exact (Finset.sum_congr rfl (fun k _ => value k)).trans (hp i (y j))

theorem part_closed {W : Input n d} (cl : ClosedInput w W) (dom : DomainsClosed (fun _ => w) D)
    (idem : Idempotent w) (cc : CycleConsistent (listNetwork W) D) {u a} (ha : (u,a) ∈ D)
    (mask : Mask n d) (pinnedCl : DomainsClosed (fun _ => w) (pinned D mask)) :
    DomainsClosed (fun _ => w) (part W D mask (u,a)) := by
  intro v x hx
  have pin j := (Finset.mem_filter.mp (hx j)).1
  have old j := (Finset.mem_filter.mp (pin j)).1
  have rule j := (Finset.mem_filter.mp (hx j)).2
  refine Finset.mem_filter.mpr ⟨pinnedCl v x pin,?_⟩
  by_cases av : active W v = true
  · simp only [av,ite_true] at rule ⊢
    have reach j := (outside_spec ha (old j)).mp (rule j)
    obtain ⟨p,hp⟩ := universal_walk cc (show Nonempty (Walk (listNetwork W) u v) from ⟨(reach 0).choose⟩)
    let z (j : Fin (m+2)) : DomainAt D v := ⟨x j,old j⟩
    have compat (r) : ((listNetwork W) r).CompatibleOn D (domainOp dom) :=
      fun ts inside => cl _ (W.get_mem r) _ inside
    have walk := p.closed_on compat (fun _ => ⟨a,ha⟩) z (fun j => hp a (x j) (reach j))
    change p.Connects D (w (fun _ => a)) (w x) at walk
    rw [idem a] at walk
    exact (outside_spec ha (dom v x old)).mpr ⟨p,walk⟩
  · simp only [av] at rule ⊢
    have same : x = fun _ => x 0 := funext (fun j => Option.some.inj ((rule j).symm.trans (rule 0)))
    rw [same,idem]; exact rule 0

end ZhukCSP.PolySolve
