import ZhukCSP.AbsorbingSharedRows
import ZhukCSP.MinimalProjections
import ZhukCSP.PrimeBridgeRestriction

namespace ZhukCSP

open LinearShared

/-- The absorbing and central cases of 8.13, allowing a different
absorption term at each coordinate. A finite chain changes the inputs
one at a time. Rectangularity turns the chain into a common reduced tail. -/
theorem shared_restrict_absorbing [Fintype V] {A : V → Type} {w : ∀ v, Op (A v) n}
    (hi : ∀ v, Idempotent (w v)) {R : Set ((v : V) → A v)} (cl : IsSubuniverse (singleAlg (piOp w)) R)
    {C : (v : V) → Set (A v)} (abs : ∀ v, Absorbing (singleAlg (w v)) (C v) Set.univ)
    (u : V) (O : Set V) (full : ∀ a ∈ C u, ∃ x ∈ R, (∀ v, x v ∈ C v) ∧ x u = a)
    (rect : RectangularAt (projection {s ∈ R | ∀ v, s v ∈ C v} u O)) {a b : A u} (ha : a ∈ C u) (hb : b ∈ C u) :
    Shared (projection R u O) a b ↔ Shared (projection {s ∈ R | ∀ v, s v ∈ C v} u O) a b := by
  classical
  let P := projection {s ∈ R | ∀ v, s v ∈ C v} u O
  have trans {a b c} : Shared P a b → Shared P b c → Shared P a c := by
    rintro ⟨l,al,bl⟩ ⟨r,br,cr⟩
    exact ⟨r,rect al bl br,cr⟩
  constructor
  · rintro ⟨tail,⟨x,hx,xa,xt⟩,y,hy,yb,yt⟩
    obtain ⟨s,hs,cs,sa⟩ := full a ha
    obtain ⟨z,hz,cz,zb⟩ := full b hb
    have ev (i : V) : AlgHom (singleAlg (piOp w)) (singleAlg (w i)) (fun x => x i) := fun _ _ => rfl
    obtain ⟨k,_,_,_,_,t,ab⟩ := absorbing_coordinate_box ev abs
    let point (F : Finset (Fin k)) := t.eval (singleAlg (w u)) (fun i => if i ∈ F then b else a)
    have init : point ∅ = a := by simpa only [point,Finset.notMem_empty,ite_false] using term_idem (M := singleAlg (w u)) (fun _ => hi u) t a
    have endpoint : point Finset.univ = b := by
      simpa only [point,Finset.mem_univ,ite_true] using term_idem (M := singleAlg (w u)) (fun _ => hi u) t b
    have reach (F : Finset (Fin k)) : Shared P a (point F) := by
      induction F using Finset.induction_on with
      | empty =>
        rw [init]
        have row : P a (fun v => s v.val) := ⟨s,⟨hs,cs⟩,sa,fun _ => rfl⟩
        exact ⟨_,row,row⟩
      | insert j F fresh ih =>
        have edge := absorption_shared_edge cl t ab hs cs hz cz hx hy (xa.trans sa.symm) (yb.trans zb.symm)
          (fun v : O => (xt v).trans (yt v).symm) F j fresh
        exact trans ih (by simpa only [sa,zb,point] using edge)
    exact endpoint ▸ reach Finset.univ
  · rintro ⟨tail,⟨x,⟨hx,_⟩,xa,xt⟩,y,⟨hy,_⟩,yb,yt⟩
    exact ⟨tail,⟨x,hx,xa,xt⟩,y,hy,yb,yt⟩

theorem absorbing_central_incidence_network [Fintype V] [Fintype A] {D : Domains V A}
    {net : J → Table V A} {w : ∀ v, Op (DomainAt D v) n}
    (hi : ∀ v, Idempotent (w v)) (cl : ∀ r, (net r).CompatibleOn D w)
    {E : Domains V A} (le : E ⊆ D) (strong : ∀ v, BinaryAbsorbs (singleAlg (w v)) (domainFiber D E v) ∨
      IsCentral (w v) (domainFiber D E v)) (sd : SolutionsSubdirect net E) (u : V) (O : Set V)
    (rect : RectangularAt (projection {s ∈ tableSolutions net D | ∀ v, s v ∈ domainFiber D E v} u O))
    {a b : DomainAt D u} (ha : a ∈ domainFiber D E u) (hb : b ∈ domainFiber D E u) :
    Shared (projection (tableSolutions net D) u O) a b ↔
      Shared (projection {s ∈ tableSolutions net D | ∀ v, s v ∈ domainFiber D E v} u O) a b := by
  apply shared_restrict_absorbing hi (tableSolutions_closed cl) (fun v => absorbing_of_binary_or_central (strong v)) u O _ rect ha hb
  intro x hx
  obtain ⟨s,hs,e⟩ := sd u x.val hx
  exact ⟨fun v => ⟨s v,le (hs.1 v)⟩,hs.2,hs.1,Subtype.ext e⟩

end ZhukCSP
