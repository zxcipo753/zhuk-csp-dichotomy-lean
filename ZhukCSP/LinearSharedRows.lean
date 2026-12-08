import ZhukCSP.MinimalLinearProjections
import ZhukCSP.RectangularCoordinates

namespace ZhukCSP.LinearShared

variable {V : Type} {A : V → Type} (w : ∀ i, Op (A i) (m+2))

/-- Operation on three full witnesses of the original pp formula. -/
def mix (x y z : (v : V) → A v) (v : V) := heapMinor (w v) (x v) (y v) (z v)

theorem mix_mem {R : Set ((v : V) → A v)} (cl : IsSubuniverse (singleAlg (piOp w)) R)
    {x y z} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) : mix w x y z ∈ R := by
  let t : Fin (m+2) → (v : V) → A v := Fin.cons x (Fin.cons z (fun _ => y))
  have h := cl () t (Fin.forall_fin_succ.mpr ⟨hx,Fin.forall_fin_succ.mpr ⟨hz,fun _ => hy⟩⟩)
  have eqn : piOp w t = mix w x y z := by
    funext v; apply congrArg (w v)
    funext i; exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  exact eqn ▸ h

theorem heap_diag {v : Op X (m+2)} (idem : Idempotent v) (a : X) : heapMinor v a a a = a := by
  have eqn : Fin.cons a (Fin.cons a (fun _ : Fin m => a)) = fun _ => a := by
    funext i; exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  exact (congrArg v eqn).trans (idem a)

theorem kernel_mix_right {v : Op X (m+2)} (idem : Idempotent v) {a b : X} (c : X)
    (same : (primeKernel v).r a b) : (primeKernel v).r c (heapMinor v a b c) := by
  intro p _ f onto hom
  simp [map_heapMinor idem onto hom,same p f onto hom]

theorem kernel_mix_left {v : Op X (m+2)} (idem : Idempotent v) (a b : X) :
    (primeKernel v).r a (heapMinor v a b b) := by
  intro p _ f onto hom
  simp [map_heapMinor idem onto hom]

/-- One exposed anchor, all other exposed columns, and existential private
columns. The tagged formula also exposes a prime-kernel class representative
for every private column, as in 8.14. -/
def projection (R : Set ((v : V) → A v)) (u : V) (O : Set V) (a : A u) (tail : (i : O) → A i.val) :=
  ∃ x ∈ R, x u = a ∧ ∀ i : O, x i.val = tail i

def tagged (R : Set ((v : V) → A v)) (u : V) (O : Set V) (a : A u)
    (tail : ((i : O) → A i.val) × ((j : {v : V // v ≠ u ∧ v ∉ O}) → A j.val)) :=
  ∃ x ∈ R, x u = a ∧ (∀ i : O, x i.val = tail.1 i) ∧
    ∀ j : {v : V // v ≠ u ∧ v ∉ O}, (primeKernel (w j.val)).r (x j.val) (tail.2 j)

theorem shared_tagged_iff {R : Set ((v : V) → A v)} {u : V} {O : Set V} {a b : A u} :
    Shared (tagged w R u O) a b ↔ ∃ x ∈ R, ∃ y ∈ R, x u = a ∧ y u = b ∧
      (∀ i : O, x i.val = y i.val) ∧ ∀ j : {v : V // v ≠ u ∧ v ∉ O},
        (primeKernel (w j.val)).r (x j.val) (y j.val) := by
  constructor
  · rintro ⟨tail,⟨x,hx,xa,xt,xh⟩,y,hy,yb,yt,yh⟩
    exact ⟨x,hx,y,hy,xa,yb,fun i => (xt i).trans (yt i).symm,
      fun j => (primeKernel _).trans (xh j) ((primeKernel _).symm (yh j))⟩
  · rintro ⟨x,hx,y,hy,xa,yb,xt,xh⟩
    exact ⟨(fun i => y i.val,fun j => y j.val),⟨x,hx,xa,xt,xh⟩,
      y,hy,yb,fun _ => rfl,fun _ => (primeKernel _).refl _⟩

end ZhukCSP.LinearShared
