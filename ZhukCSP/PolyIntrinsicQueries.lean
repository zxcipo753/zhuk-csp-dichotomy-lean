import ZhukCSP.PolyPaidProgram

namespace ZhukCSP.PolyMeter

open Search Program PolyLaws PolyLaws.Parameters PolySolve PolyWeakening PolyMixed PolyIrreducibility
variable {w : Op (Fin d) (m+2)} {D : State n d} {P : Parameters w D}
local instance (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩

theorem query_local (a : Q) : Within 0 (request a) :=
  (request_fits (ok := fun _ => True) a trivial).within

theorem filter_local [Encodable A] [DecidableEq A] (D : Finset A) (q : A → Q) :
    Within 0 (domainFilter D (fun a => request (q a))) :=
  (domainFilter_fits D _ (fun a _ => request_fits (ok := fun _ => True) (q a) trivial)).within

theorem component_local (W : Input n d) (D : State n d) (mask u) : Within 0 (component W D mask u) :=
  (component_fits (ok := fun _ => True) W D mask u (fun _ _ => trivial)).within

theorem probes_local (P : Parameters w D) (W : Input n d) : Within 0 (missingPoint P W) :=
  (missingPoint_fits (ok := fun _ => True) P W (fun _ => trivial)).within

theorem learned_local (P : Parameters w D) (W : Input n d) (t) :
    Within 0 (recover (fun x => request (W,P.pin x)) t) :=
  (recover_fits (ok := fun _ => True) _ t (fun _ => request_fits _ trivial)
    (fun i => Finset.le_sup (f := P.dim) (Finset.mem_univ i))
    (fun i => Finset.le_sup (f := P.p) (Finset.mem_univ i))).within

theorem componentCut_local (L : Layout P) (W : Input n d) (u t) : Within 0 (componentCut L W u t) :=
  (componentCut_fits (ok := fun _ => True) L W u t (fun _ _ _ => trivial)
    (fun i => (Finset.le_sup (f := L.width) (Finset.mem_univ i)).trans (Nat.le_max_left ..))
    (fun i => (Finset.le_sup (f := P.p) (Finset.mem_univ i)).trans (Nat.le_max_right ..))).within

end ZhukCSP.PolyMeter
