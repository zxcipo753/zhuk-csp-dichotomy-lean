import ZhukCSP.PrimDomainInput

namespace ZhukCSP.Stored

open Search PolyPreprocess PolySolve PolyIrreducibility

def zeroLabels (cols : ChartData d) (a : Fin d) : Prim Bool :=
  flipped (Prim.anyList (fun c => flipped (Prim.seq (Prim.read c.residues a) zeroWord)) cols)

theorem zeroLabels_spec (cols : ChartData d) (a : Fin d) :
    (zeroLabels cols a).1 = true ↔ ∀ c ∈ cols, c.residues.get a = 0 := by
  simp only [zeroLabels,flipped_spec,Prim.anyList_spec,not_exists,not_and]
  change (∀ c ∈ cols, ¬ ¬ (zeroWord (c.residues.get a)).1 = true) ↔ _
  simp only [not_not,zeroWord_spec]

theorem zeroLabels_cost (cols : ChartData d) (a : Fin d) : (zeroLabels cols a).2 ≤ (1+cols.length*7)+1 := by
  apply Nat.add_le_add_right (Prim.anyList_cost _ _ 3 ?_) 1
  intro c
  change (1+(zeroWord (c.residues.get a)).steps)+1 ≤ 3
  rw [zeroWord_cost]

/-- The origin of the quotient product pins every stored chart column to zero. -/
def originBoard (tree : LookupTree (Fin d) (FibreData d)) (D : Board n d Bool) :=
  board n d fun z => Prim.both (atCell D z) fun _ =>
    Prim.seq (readFibre tree D z.1) fun leaf => zeroLabels leaf.chart z.2

def originSet (C : PolyPreprocess.Catalog d) (D : State n d) :=
  D.filter (fun z => (columnsAt C.charts D z.1).all (fun c => c.residues.get z.2 == 0))

theorem originBoard_spec (C : PolyPreprocess.Catalog d) (D : Board n d Bool) :
    domainSet (originBoard (prepareFibre C) D).1 = originSet C (domainSet D) := by
  ext z
  rw [domain_mem,originBoard,at_board,Prim.both_spec,← domain_mem,originSet,Finset.mem_filter]
  apply and_congr_right
  intro _
  change (zeroLabels (readFibre (prepareFibre C) D z.1).1.chart z.2).1 = true ↔ _
  rw [readFibre_spec,zeroLabels_spec,List.all_eq_true]
  simp only [beq_iff_eq]

def chartWidth (C : PolyPreprocess.Catalog d) :=
  Finset.univ.sup (fun U : Finset (Fin d) => ((chartLookup C.charts U).getD []).length)

def originBound (n d width : Nat) := boardBound n d (3+((1+d*6)+((1+width*7)+1)))

theorem originBoard_cost (C : PolyPreprocess.Catalog d) (D : Board n d Bool) :
    (originBoard (prepareFibre C) D).2 ≤ originBound n d (chartWidth C) := by
  apply board_cost
  intro z
  apply (Prim.both_cost _ _).trans
  apply Nat.add_le_add_left
  apply Nat.add_le_add (readFibre_cost C D z.1)
  apply (zeroLabels_cost _ _).trans
  rw [readFibre_spec]
  have le : (columnsAt C.charts (domainSet D) z.1).length ≤ chartWidth C :=
    Finset.le_sup (f := fun U => ((chartLookup C.charts U).getD []).length) (Finset.mem_univ _)
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right 7 le) 1) 1

theorem originSet_pin {T : Template S (Fin d)} (C : PolyPreprocess.Catalog d) (good : C.Valid T)
    {D : State n d} (dom : DomainsClosed (fun _ => C.apply) D) (live : ∀ v, ∃ a, (v,a) ∈ D) :
    originSet C D = (C.parameters good dom live).pin 0 := by
  let cols := columnsAt C.charts D
  let P := C.parameters good dom live
  have exactAt := lookup_exact C.charts good.coordinates dom live
  ext ⟨v,a⟩
  rw [originSet,Finset.mem_filter,List.all_eq_true,P.mem_pin]
  simp only [beq_iff_eq]
  have coord (mem : (v,a) ∈ D) (i : Fin (cols v).length) :
      (P.chart v).read ⟨a,mem⟩ i = P.eval 0 v i ↔ ((cols v).get i).residues.get a = 0 := by
    let c := (cols v).get i
    have info := (exactAt v).choose_spec.2.1 c ((cols v).get_mem i)
    let _ : _root_.Fact c.modulus.Prime := ⟨info.1⟩
    have lt := info.2.2 a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩)
    change (↑(c.residues.get a) : ZMod c.modulus) = (ZMod.ringEquivCongr _) 0 ↔ _
    rw [map_zero]
    exact ⟨fun h => (ZMod.val_natCast_of_lt lt).symm.trans ((congrArg ZMod.val h).trans ZMod.val_zero),
      fun h => by rw [h,Nat.cast_zero]⟩
  constructor
  · rintro ⟨mem,atZero⟩
    exact ⟨mem,funext (fun i => (coord mem i).mpr (atZero _ ((cols v).get_mem i)))⟩
  · rintro ⟨mem,eqn⟩
    refine ⟨mem,fun c hc => ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    exact (coord mem i).mp (congrFun eqn i)

/-- Test the origin by the strictly lower recursive solver before taking a
further affine refinement step. -/
def atOrigin (tree : LookupTree (Fin d) (FibreData d)) (next : Residual n d) : Residual n d := fun child q => do
  let D ← originBoard tree q.dom
  let yes ← Prim.call fun _ => child {q with dom := D}
  Prim.branch yes (fun _ => Prim.ret (.inl true)) (fun _ => Prim.call fun _ => next child q)

def atOriginModel (C : PolyPreprocess.Catalog d) (next : ModelResidual n d) : ModelResidual n d :=
  fun sub qs D => if sub qs (originSet C D) then .inl true else next sub qs D

theorem atOrigin_agrees (C : PolyPreprocess.Catalog d) (next : Residual n d) (finish : ModelResidual n d)
    (h : ResidualAgrees next finish k r) :
    ResidualAgrees (atOrigin (prepareFibre C) next) (atOriginModel C finish) k r := by
  intro child sub agree q cap
  let D := (originBoard (prepareFibre C) q.dom).1
  have val := agree {q with dom := D} cap
  change (child {q with dom := D}).1 = sub (network q.rows) (domainSet D) at val
  rw [show domainSet D = _ from originBoard_spec C q.dom] at val
  change Sum.map id domainSet (Prim.branch (child {q with dom := D}).1 _ _).1 = _
  rw [val,atOriginModel]
  cases sub (network q.rows) (originSet C (domainSet q.dom)) with
  | true => rfl
  | false => exact h child sub agree q cap

theorem atOrigin_valid {T : Template S (Fin d)} (C : PolyPreprocess.Catalog d) (cert : C.Valid T)
    (finish : ModelResidual n d) (h : ResidualValid C finish k) : ResidualValid C (atOriginModel C finish) k := by
  intro sub lim ok qs D dom cl ar room linear
  have fallback := h sub lim ok qs D dom cl ar room linear
  obtain ⟨_,_,live,big,skip⟩ := linear
  let P := C.parameters cert dom live
  change (match (if sub qs (originSet C D) then Sum.inl true else finish sub qs D) with
    | .inl b => _ | .inr E => _)
  cases yes : sub qs (originSet C D) with
  | false => exact fallback
  | true =>
    rw [originSet_pin C cert dom live] at yes
    have smaller := rank_drop_domain (qs := qs) ar (by omega : 0 < largest D)
      (quotient_cap P cert.priority skip big (largest_cap D) 0)
    obtain ⟨s,hs,rows⟩ := (ok qs (P.pin 0) ar cl (quotient_closed P cert.special.1.2.1 0)
      (Or.inr (smaller.trans_le room))).mp yes
    exact ⟨fun _ => ⟨s,fun v => ((P.mem_pin 0 v (s v)).mp (hs v)).choose,rows⟩,fun _ => rfl⟩

theorem atOrigin_cost (C : PolyPreprocess.Catalog d) (next : Residual n d) (child : Frame n d → Prim Bool)
    (q : Frame n d) (h : ChildBound child f) :
    (atOrigin (prepareFibre C) next child q).2 ≤ originBound n d (chartWidth C)+
      ((1+f n q.rowCount)+(1+(1+(next child q).2))) := by
  let D := (originBoard (prepareFibre C) q.dom).1
  have c := h {q with dom := D}
  change (child {q with dom := D}).steps ≤ f n q.rowCount at c
  apply Nat.add_le_add (originBoard_cost C q.dom)
  apply Nat.add_le_add (Nat.add_le_add_left c 1)
  change (Prim.branch (child {q with dom := D}).1 _ _).steps ≤ _
  cases (child {q with dom := D}).1 with
  | false => rfl
  | true => change 1+0 ≤ 1+(1+_); omega

theorem atOrigin_polynomial (C : PolyPreprocess.Catalog d) (next : ∀ {n}, Residual n d)
    (hp : ResidualPolynomial @next k r) :
    ResidualPolynomial (fun {n} => atOrigin (prepareFibre C) (next (n := n))) k r := by
  intro f hf
  obtain ⟨g,hg,tail⟩ := hp f hf
  have localCost : PolyBound (fun n _ => originBound n d (chartWidth C)) := by
    unfold originBound boardBound
    exact bound_add (bound_const 2) (bound_mul bound_vars (bound_const _))
  refine ⟨fun n m => originBound n d (chartWidth C)+((1+f n m)+(1+(1+g n m))),
    bound_add localCost (bound_add (bound_add (bound_const 1) hf)
      (bound_add (bound_const 1) (bound_add (bound_const 1) hg))),?_⟩
  intro n child h q b
  apply (atOrigin_cost C next child q h).trans
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (tail child h q b) 1) 1) _) _

end ZhukCSP.Stored
