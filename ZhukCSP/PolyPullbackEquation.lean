import ZhukCSP.PolyPullMachine

namespace ZhukCSP.PolyLaws.Parameters

open Search PolyCoordinate PolyMixed Gaussian

variable {w : Op (Fin d) (m+2)} {D : State n d} {P : Parameters w D}

theorem Layout.output_heap (L : Layout P) (hp : PolySolve.scalarOK P)
    (x y z : Space P.p P.dim) : L.output (x-y+z) = L.output x - L.output y + L.output z := by
  let a : Fin (m+2) → Space P.p P.dim := Fin.cons x (Fin.cons z (fun _ => y))
  have key : (fun i b => ∑ j, a j i b) = x-y+z := by
    rw [← sum_heap_minor m (PolySolve.space_idem P hp) x y z]
    funext i b; simp only [sumOp,Finset.sum_apply,a]
  funext i j
  let l := L.address i j
  let f := ZMod.ringEquivCongr (L.modulus i j)
  let read (u : Space P.p P.dim) := f (P.eval u l.1 l.2)
  change read (x-y+z) = read x - read y + read z
  have sumEq : read (x-y+z) = ∑ r, read (a r) := by
    change f (P.eval (x-y+z) l.1 l.2) = _
    rw [← key,P.hom,map_sum]
  rw [sumEq,← sum_heap_minor m (hp i) (read x) (read y) (read z)]
  apply Finset.sum_congr rfl; intro r _
  exact Fin.cases rfl (fun r => Fin.cases rfl (fun _ => rfl) r) r

local instance (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩

/-- Evaluate the original coordinates at the origin or a unit vector of
one prime block. A pulled row uses precisely these samples. -/
def Layout.sample (L : Layout P) (i : Fin P.blocks) : Option (Fin (P.dim i)) → Tuple (ZMod (P.p i)) (L.width i)
  | none => L.output 0 i
  | some j => L.output (unitAt i j) i

/-- Pull an affine equation back by a dense row scan. Keep the measured
scan as the implementation, so the resource proof uses the same loop. -/
def Layout.pull (L : Layout P) (i : Fin P.blocks) (r : Row (ZMod (P.p i)) (L.width i)) :
    Row (ZMod (P.p i)) (P.dim i) := (pullMachine r (L.sample i) 1 1).1

theorem Layout.pull_result (L : Layout P) (i : Fin P.blocks) (r : Row (ZMod (P.p i)) (L.width i)) :
    L.pull i r = ⟨Vector.ofFn (fun j => r.dot (L.output (unitAt i j) i) - r.dot (L.output 0 i)),
      r.rhs - r.dot (L.output 0 i)⟩ :=
  pullMachine_result r (L.sample i) 1 1

theorem Layout.pull_iff (L : Layout P) (hp : PolySolve.scalarOK P) (i : Fin P.blocks)
    (r : Row (ZMod (P.p i)) (L.width i)) (x : Space P.p P.dim) :
    (L.pull i r).dot (x i) = (L.pull i r).rhs ↔ r.dot (L.output x i) = r.rhs := by
  rw [Layout.pull_result]
  let h (x : Space P.p P.dim) := r.dot (L.output x i)
  have heap (a b c : Space P.p P.dim) : h (a-b+c) = h a - h b + h c := by
    simp only [h,L.output_heap hp,Row.dot,Pi.add_apply,Pi.sub_apply,mul_add,mul_sub,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
  let f : Space P.p P.dim →+ ZMod (P.p i) :=
    { toFun := fun u => h u - h 0
      map_zero' := sub_self _
      map_add' := by intro a b; have law := heap a 0 b; rw [sub_zero] at law; rw [law]; abel }
  let g := (f.comp (AddMonoidHom.single (fun j => Tuple (ZMod (P.p j)) (P.dim j)) i)).toZModLinearMap (P.p i)
  have dot : (Row.mk (Vector.ofFn (fun j => h (unitAt i j) - h 0)) (r.rhs - h 0)).dot (x i) = (functionalRow g 0).dot (x i) := rfl
  rw [dot,dot_functionalRow]
  change f (Pi.single i (x i)) = r.rhs - h 0 ↔ h x = r.rhs
  rw [← factors P.prime P.distinct i f x]
  exact sub_left_inj

end ZhukCSP.PolyLaws.Parameters
