import ZhukCSP.StrongParentLinks

namespace ZhukCSP.Simplified

variable {A B : StrategyCarrier m} [Nonempty A] [Nonempty B] {R : A → B → Prop}

def fullColumns (R : A → B → Prop) : Set B := {b | ∀ a, R a b}

omit [Nonempty B] in
theorem fullColumns_central (cl : Compatible (algebra A) (algebra B) R) (sd : Subdirect R)
    (free : BinaryFree (algebra A)) : Central (algebra B) (fullColumns R) :=
  central_of_relational ⟨B.special,A,inferInstance,inferInstance,A.op,(fun b a => R a b),A.special,
    ⟨sd.2,sd.1⟩,fun s x y h => cl s y x h,free,fun _ => Iff.rfl⟩

/-- The binary-absorption conclusion of Lemma 72. Impose all tests on the same
binary term. One projection supplies the free label power and the other supplies
a point satisfying the central tests with the two arguments interchanged. -/
theorem fullColumns_binary (cl : Compatible (algebra A) (algebra B) R) (sd : Subdirect R)
    (free : BACFree A) (live : (fullColumns R).Nonempty) : BinaryAbsorbs (algebra B) (fullColumns R) := by
  classical
  let U := fullColumns R
  let _ : Nonempty U := live.to_subtype
  let E := B × U
  let I := E × A
  let Q := labelPower A I
  let args (p : E) : Fin 2 → B := ![p.1,p.2.val]
  let rev (p : E) : Fin 2 → B := ![p.2.val,p.1]
  let V := labelPower B (Fin 2 → B)
  let terms : Set V := {f | ∃ t : Term (oneOpSig (m+2)) (Fin 2), ∀ z, t.eval (algebra B) z = f z}
  have tc : IsSubuniverse (algebra V) terms := by
    intro s f h; choose t ht using h
    exact ⟨.app s t,fun z => congrArg B.op (funext (fun j => ht j z))⟩
  let T := V.sub terms tc
  let proj (j : Fin 2) : T := ⟨fun z => z j,.var j,fun _ => rfl⟩
  let J (v : Q) (t : T) := ∀ i : I, R (v i) (t.val (args i.1))
  have jc : Compatible (algebra Q) (algebra T) J := fun s v t h i =>
    cl s (fun j => v j i) (fun j => (t j).val (args i.1)) (fun j => h j i)
  let W := relationCarrier jc
  let f (p : W) : Q := p.val.1
  let g (i : E) (p : W) := p.val.2.val (rev i)
  have hf : W.Hom Q f := fun _ _ => rfl
  have hg (i : E) : W.Hom B (g i) := fun _ _ => rfl
  have onto (v : Q) : ∃ p, f p = v := ⟨⟨(v,proj 1),fun i => i.1.2.property (v i)⟩,rfl⟩
  choose lift rel using sd.2
  let init : W := ⟨(fun i => lift i.1.1,proj 0),fun i => rel i.1.1⟩
  have first : ∀ i, g i init ∈ U := fun i => i.2.property
  have cen := fullColumns_central cl sd free.1
  obtain ⟨p,good,val⟩ := free_box_onto hf onto hg (free_label_power free I) (Or.inr cen)
    ⟨init,first⟩ (fun i : I => i.2)
  obtain ⟨t,eval⟩ := p.val.2.property
  have order (z : E) : t.eval (algebra B) (args z) ∈ U := by
    intro a
    have e : p.val.1 (z,a) = a := congrFun val (z,a)
    exact (congrArg₂ R e (eval (args z)).symm).mp (p.property (z,a))
  have flip (z : E) : t.eval (algebra B) (rev z) ∈ U :=
    (congrArg (· ∈ U) (eval (rev z))).mpr (good z)
  refine ⟨by decide,Set.subset_univ _,(Classical.choose_spec cen.absorbs).2.2.1,
    fun _ _ _ => trivial,t,?_⟩
  intro x j _ h
  have eta : ![x 0,x 1] = x := by funext k; fin_cases k <;> rfl
  fin_cases j
  · exact eta ▸ order (x 0,⟨x 1,h 1 (by decide)⟩)
  · exact eta ▸ flip (x 1,⟨x 0,h 0 (by decide)⟩)

/-- Lemma 72. Universal neighbors form a nonempty simultaneous BA and central
subuniverse, assuming only linkage on the left carrier. -/
theorem linked_fullColumns (cl : Compatible (algebra A) (algebra B) R) (sd : Subdirect R)
    (free : BACFree A) (linked : ∀ x y, ∃ n, overlapPower R n x y) :
    (fullColumns R).Nonempty ∧ BinaryAbsorbs (algebra B) (fullColumns R) ∧ Central (algebra B) (fullColumns R) := by
  choose length enough using linked
  let n := (Finset.univ : Finset (A × A)).sup (fun p => length p.1 p.2)
  have bound (x y) : overlapPower R n x y :=
    overlap_mono sd x y (Finset.le_sup (Finset.mem_univ (x,y))) (enough x y)
  have descend (k) : (∀ x y, overlapPower R k x y) → ∀ x y, Shared R x y := by
    induction k with
    | zero => exact id
    | succ k ih =>
      intro h; apply ih
      exact shared_full_of_no_centers A.special A.special free.1 free.relational free.relational
        (overlap_compatible cl k) ⟨fun x => ⟨x,overlap_refl sd _ x⟩,fun x => ⟨x,overlap_refl sd _ x⟩⟩ h
  have hit := common_neighbor_of_pairs free cl (descend n bound)
  exact ⟨hit,fullColumns_binary cl sd free hit,fullColumns_central cl sd free.1⟩

end ZhukCSP.Simplified

