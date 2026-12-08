import ZhukCSP.CoverIrreducibility

namespace ZhukCSP.Simplified

variable {J V A : Type} (net : J → Table V A) (u : V)

def reachableVars : Set V := {v | Nonempty (Walk net u v)}

def componentRows : Set J := {r | ∃ i, (net r).scope i ∈ reachableVars net u}

theorem row_reachable {r : J} (h : r ∈ componentRows net u) (i : Fin (net r).arity) :
    (net r).scope i ∈ reachableVars net u := by
  obtain ⟨j,⟨p⟩⟩ := h
  exact ⟨Walk.step r j i p⟩

theorem component_unfragmented : ¬ Fragmented (fun r : componentRows net u => net r.val) := by
  rintro ⟨O,⟨_,left,r,i,rfl⟩,⟨_,right,s,j,rfl⟩,cut⟩
  have constant {v} (p : Walk net u v) : u ∈ O ↔ v ∈ O := by
    induction p with
    | nil => exact Iff.rfl
    | step k f g p ih =>
      rcases cut ⟨k,f,⟨p⟩⟩ with yes | no
      · exact ih.trans ⟨fun _ => yes g,fun _ => yes f⟩
      · exact ih.trans ⟨fun x => (no f x).elim,fun x => (no g x).elim⟩
  obtain ⟨p⟩ := row_reachable net u r.property i
  obtain ⟨q⟩ := row_reachable net u s.property j
  exact right ((constant q).mp ((constant p).mpr left))

/-- A solution on the entire component of u can be glued to any solution
on the original network. In particular rows with empty scope remain satisfied. -/
theorem restore_component {D : Domains V A} {x y : V → A} (old : NetworkSolution net D x)
    (inside : NetworkSolution (fun r : componentRows net u => net r.val) D y) :
    ∃ s, NetworkSolution net D s ∧ s u = y u := by
  classical
  let s (v : V) := if v ∈ reachableVars net u then y v else x v
  have root : u ∈ reachableVars net u := ⟨Walk.nil u⟩
  refine ⟨s,⟨fun v => ?_,fun r => ?_⟩,ite_eq_left root⟩
  · dsimp [s]; split <;> first | exact inside.1 v | exact old.1 v
  · change s ∘ (net r).scope ∈ (net r).rows
    by_cases hit : r ∈ componentRows net u
    · have e : s ∘ (net r).scope = y ∘ (net r).scope := funext (fun i => ite_eq_left (row_reachable net u hit i))
      rw [e]; exact inside.2 ⟨r,hit⟩
    · have e : s ∘ (net r).scope = x ∘ (net r).scope := funext (fun i => ite_eq_right (fun h => hit ⟨i,h⟩))
      rw [e]; exact old.2 r

/-- Theorem 43 on any nonlinked variable component of an irreducible
instance, even if other components are linked. Every inhabited pin works. -/
theorem nonlinked_component_safe [Fintype V] [Fintype J] {D : Domains V A} (irr : Irreducible net D)
    (nl : ¬ InstanceLinked (fun r : componentRows net u => net r.val) D)
    {C : Set A} (live : ∃ a ∈ C, (u,a) ∈ D) :
    (∃ s, NetworkSolution net D s) ↔ ∃ s, NetworkSolution net D s ∧ s u ∈ C := by
  classical
  let Ω := componentRows net u
  let _ : Fintype Ω := Fintype.ofFinite _
  have proj : ProjectedInstance net D (fun r : Ω => net r.val) D := by
    refine ⟨Function.Embedding.refl _,fun _ _ => Iff.rfl,fun r => ⟨r.val,id,fun _ => rfl,?_⟩⟩
    exact fun t => ⟨fun h => ⟨t,h,rfl⟩,fun ⟨_,h,rfl⟩ => h⟩
  have sd := ((irr V Ω _ D proj).resolve_left (component_unfragmented net u)).resolve_left nl
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,ha,hd⟩ := live
    obtain ⟨y,hy,e⟩ := sd u a hd
    obtain ⟨s,hs,atRoot⟩ := restore_component net u hx hy
    exact ⟨s,hs,(atRoot.trans e) ▸ ha⟩
  · rintro ⟨x,hx,_⟩; exact ⟨x,hx⟩

end ZhukCSP.Simplified
