import ZhukCSP.SubdirectStrongSupports

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m} [Nonempty X] [Nonempty Y]
    {R : X → Y → Prop} {B : Subalg X} {C : Subalg Y}

/-- Lemma 90 for the image of a parent under any presented quotient. -/
theorem strong_common_neighbor (cl : Compatible (algebra X) (algebra Y) R) (sd : Subdirect R)
    (b : Strong B (Subalg.full X)) (c : Strong C (Subalg.full Y)) (F : Factor X)
    (free : BACFree (B.image F.hom).alg) (hit : (neighbors R B ∩ C.elts).Nonempty)
    (seed : ∃ y, ∀ q, quotientIncidence R B F q y) :
    ∃ y ∈ C.elts, ∀ q, quotientIncidence R B F q y := by
  let L := (B.image F.hom).alg
  let _ : Nonempty L := (B.image F.hom).live.to_subtype
  let K := equalityCongruence (algebra Y)
  let J := quotientIncidence R B F
  have comp := quotientIncidence_compatible cl B F
  obtain ⟨y,hy⟩ := seed
  have go {U : Subalg Y} (p : TaggedHistory (Subalg.full Y) U)
      (occ : (neighbors R B ∩ U.elts).Nonempty) : ClassLift J K U.elts := by
    induction p with
    | root => exact ⟨fun _ => y,fun i => ⟨trivial,hy i⟩,fun _ _ => rfl⟩
    | @next E U T σ p st ih =>
      have prev := occ.mono (Set.inter_subset_inter_right _ st.1.subset)
      obtain ⟨meet,alt⟩ := subdirect_strong_supports cl sd b p.strong prev
      have live : (support J ∩ U.elts).Nonempty := (quotientIncidence_support R B F).symm ▸ occ
      cases T with
      | localStep t => exact (ih prev).local_step free comp st live ((quotientIncidence_support R B F).symm ▸ meet)
      | factor t =>
        exact (ih prev).factor_pin free comp st (fun x _ eqn => (show x = _ from eqn) ▸ σ.refl x)
          ((quotientIncidence_support R B F).symm ▸ alt st) live
  obtain ⟨w,hw,same⟩ := go c.tagged.some hit
  let o : L := Classical.choice inferInstance
  exact ⟨w o,(hw o).1,fun i => (congrArg (J i) (show w i = w o from same i o)).mp (hw i).2⟩

/-- Full quotient image of a binary relation restricted at both endpoints. -/
def LabelPairs {X : StrategyCarrier m} (P : X → X → Prop) (B : Subalg X) (F : Factor X) :=
  ∀ i j : (B.image F.hom).alg, ∃ x ∈ B.elts, ∃ y ∈ B.elts, F.map x = i.val ∧ F.map y = j.val ∧ P x y

omit [Nonempty X] [Nonempty Y] in
theorem common_neighbor_of_label_pairs (cl : Compatible (algebra X) (algebra Y) R) (B : Subalg X) (F : Factor X)
    (free : BACFree (B.image F.hom).alg) (pairs : LabelPairs (Shared R) B F) :
    ∃ y, ∀ i, quotientIncidence R B F i y := by
  let _ : Nonempty (B.image F.hom).alg := (B.image F.hom).live.to_subtype
  apply common_neighbor_of_pairs free (quotientIncidence_compatible cl B F)
  intro i j
  obtain ⟨x,bx,y,by',ex,ey,z,xz,yz⟩ := pairs i j
  exact ⟨z,⟨x,bx,ex,xz⟩,⟨y,by',ey,yz⟩⟩

/-- Halve the overlap length at a free strong parent. A common neighbor inside
the parent gives a complete column in its quotient relation. -/
theorem halve_strong_overlap (cl : Compatible (algebra X) (algebra X) S)
    (diag : ∀ x, S x x) (b : Strong B (Subalg.full X)) (F : Factor X)
    (free : BACFree (B.image F.hom).alg) (pairs : LabelPairs (Shared S) B F) : LabelPairs S B F := by
  let Q := (B.image F.hom).alg
  let _ : Nonempty Q := (B.image F.hom).live.to_subtype
  obtain ⟨a,ba⟩ := B.live
  obtain ⟨c,bc,all⟩ := strong_common_neighbor cl ⟨fun x => ⟨x,diag x⟩,fun x => ⟨x,diag x⟩⟩ b b F free
    ⟨a,⟨a,ba,diag a⟩,ba⟩ (common_neighbor_of_label_pairs cl B F free pairs)
  let J (i j : Q) := ∃ x ∈ B.elts, ∃ y ∈ B.elts, F.map x = i.val ∧ F.map y = j.val ∧ S x y
  have comp : Compatible (algebra Q) (algebra Q) J := by
    intro s i j h; choose x bx y by' ex ey xy using h
    exact ⟨X.op x,B.closed s _ bx,X.op y,B.closed s _ by',(F.hom s _).trans (congrArg F.target.op (funext ex)),
      (F.hom s _).trans (congrArg F.target.op (funext ey)),cl s x y xy⟩
  have d (i : Q) : J i i := by
    obtain ⟨x,bx,ex⟩ := i.property; exact ⟨x,bx,x,bx,ex,ex,diag x⟩
  apply full_of_column free.1 free comp ⟨fun i => ⟨i,d i⟩,fun i => ⟨i,d i⟩⟩
  refine ⟨⟨_,c,bc,rfl⟩,?_⟩
  intro i; obtain ⟨x,bx,ex,xc⟩ := all i; exact ⟨x,bx,c,bc,ex,rfl,xc⟩

end ZhukCSP.Simplified

