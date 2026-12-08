import ZhukCSP.StrongCommonNeighbors

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m} {R : X → Y → Prop} {B : Subalg X} {C : Subalg Y}

/-- Finiteness gives one overlap length sufficient for all pairs of quotient labels. -/
theorem uniform_label_overlap (sd : Subdirect R) (B : Subalg X) (F : Factor X)
    (paths : LabelPairs (fun x y => ∃ n, overlapPower R n x y) B F) :
    ∃ n, LabelPairs (overlapPower R n) B F := by
  classical
  let Q := (B.image F.hom).alg
  choose x hx y hy ex ey n path using paths
  let bound := (Finset.univ : Finset (Q × Q)).sup (fun p => n p.1 p.2)
  exact ⟨bound,fun i j => ⟨x i j,hx i j,y i j,hy i j,ex i j,ey i j,
    overlap_mono sd _ _ (Finset.le_sup (Finset.mem_univ (i,j))) (path i j)⟩⟩

/-- Lemma 91 with a single right-hand witness for all quotient labels.
The induction halves paths whose intermediate vertices belong to the ambient algebra. -/
theorem strong_link_neighbor [Nonempty X] [Nonempty Y] (cl : Compatible (algebra X) (algebra Y) R)
    (sd : Subdirect R) (b : Strong B (Subalg.full X)) (c : Strong C (Subalg.full Y)) (F : Factor X)
    (free : BACFree (B.image F.hom).alg) (hit : (neighbors R B ∩ C.elts).Nonempty)
    (paths : LabelPairs (fun x y => ∃ n, overlapPower R n x y) B F) :
    ∃ y ∈ C.elts, ∀ i, quotientIncidence R B F i y := by
  obtain ⟨n,long⟩ := uniform_label_overlap sd B F paths
  have shorten (k) : LabelPairs (overlapPower R k) B F → LabelPairs (Shared R) B F := by
    induction k with
    | zero => exact id
    | succ k ih => exact fun prev => ih (halve_strong_overlap (overlap_compatible cl k) (overlap_refl sd k)
        b F free prev)
  exact strong_common_neighbor cl sd b c F free hit (common_neighbor_of_label_pairs cl B F free (shorten n long))

/-- Both representatives and their common neighbor are in the specified strong parents. -/
theorem strong_parent_links [Nonempty X] [Nonempty Y] (cl : Compatible (algebra X) (algebra Y) R)
    (sd : Subdirect R) (b : Strong B (Subalg.full X)) (c : Strong C (Subalg.full Y)) (F : Factor X)
    (free : BACFree (B.image F.hom).alg) (hit : (neighbors R B ∩ C.elts).Nonempty)
    (paths : LabelPairs (fun x y => ∃ n, overlapPower R n x y) B F) :
    LabelPairs (fun x y => ∃ z ∈ C.elts, R x z ∧ R y z) B F := by
  obtain ⟨z,cz,all⟩ := strong_link_neighbor cl sd b c F free hit paths
  intro i j
  obtain ⟨x,bx,ex,xz⟩ := all i
  obtain ⟨y,by',ey,yz⟩ := all j
  exact ⟨x,bx,y,by',ex,ey,z,cz,xz,yz⟩

/-- For a reflexive compatible relation, full ambient linkage modulo F gives
every ordered pair of labels already in the original restricted relation. -/
theorem strong_reflexive_label_pairs [Nonempty X] (cl : Compatible (algebra X) (algebra X) S)
    (diag : ∀ x, S x x) (b : Strong B (Subalg.full X)) (F : Factor X)
    (free : BACFree (B.image F.hom).alg)
    (paths : LabelPairs (fun x y => ∃ n, overlapPower S n x y) B F) : LabelPairs S B F := by
  obtain ⟨n,long⟩ := uniform_label_overlap ⟨fun x => ⟨x,diag x⟩,fun x => ⟨x,diag x⟩⟩ B F paths
  have shorten (k) : LabelPairs (overlapPower S k) B F → LabelPairs S B F := by
    induction k with
    | zero => exact halve_strong_overlap cl diag b F free
    | succ k ih =>
      let sd : Subdirect S := ⟨fun x => ⟨x,diag x⟩,fun x => ⟨x,diag x⟩⟩
      exact fun prev => ih (halve_strong_overlap (overlap_compatible cl k) (overlap_refl sd k) b F free prev)
  exact shorten n long

end ZhukCSP.Simplified

