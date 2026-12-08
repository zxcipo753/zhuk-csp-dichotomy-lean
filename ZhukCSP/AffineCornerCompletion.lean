import ZhukCSP.ThreeCopyPartitions
import ZhukCSP.LinearStrategyBlocks
import ZhukCSP.MinimalProjections
import ZhukCSP.SubconstraintCopies

namespace ZhukCSP

variable {I : Type} {A : I → Type} {w : (i : I) → Op (A i) (m+2)} {R : Set ((i : I) → A i)}

/-- Simultaneous completion of a cut in all prime quotients, using one old
row. Each column can have a different family of prime quotients. -/
theorem cornerExtension_lifts_primeKernel (idem : ∀ i, Idempotent (w i))
    (cl : IsSubuniverse (singleAlg (piOp w)) R) {cut : Set I} {x} (hx : x ∈ cornerExtension cut R) :
    ∃ z ∈ R, ∀ i, (primeKernel (w i)).r (z i) (x i) := by
  classical
  obtain ⟨y,first,middle,lastRow⟩ := hx
  let a := spliceTuple cut x y
  let c := spliceTuple cut y x
  let z i := heapMinor (w i) (a i) (y i) (c i)
  have mem := cl () (Fin.cons a (Fin.cons c (fun _ : Fin m => y)))
    (Fin.forall_fin_succ.mpr ⟨first,Fin.forall_fin_succ.mpr ⟨lastRow,fun _ => middle⟩⟩)
  refine ⟨z,?_,fun i p _ f onto hom => ?_⟩
  · convert mem using 1
    funext i; apply congrArg (w i)
    funext j; refine Fin.cases rfl (fun l => ?_) j; exact Fin.cases rfl (fun _ => rfl) l
  · by_cases h : i ∈ cut <;> simp [z,a,c,spliceTuple,h,map_heapMinor (idem i) onto hom]

/-- Terminal step of 8.28 for an arbitrary cut and linear subuniverses.
The old row need only agree with the proposed corner modulo each prime kernel. -/
theorem cornerExtension_meets_linear_box (idem : ∀ i, Idempotent (w i))
    (cl : IsSubuniverse (singleAlg (piOp w)) R) {cut : Set I} {x} (hx : x ∈ cornerExtension cut R)
    {C : (i : I) → Set (A i)} (lin : ∀ i, LinearStrategyBlock (w i) (C i)) (pin : ∀ i, x i ∈ C i) :
    ∃ z ∈ R, ∀ i, z i ∈ C i := by
  obtain ⟨z,hz,eqn⟩ := cornerExtension_lifts_primeKernel idem cl hx
  exact ⟨z,hz,fun i => (lin i).2 _ _ ((primeKernel (w i)).iseqv.symm (eqn i)) (pin i)⟩

theorem CopyFormula.defines_closed (F : CopyFormula I) (cl : IsSubuniverse (singleAlg (piOp w)) R) :
    IsSubuniverse (singleAlg (piOp w)) (F.defines R) := by
  intro s x hx
  choose h rows using hx
  refine ⟨fun i b => w i (fun j => h j i b),fun r => ?_⟩
  have eqn : F.read ((singleAlg (piOp w)).op s x) (fun i b => w i (fun j => h j i b)) r =
      (piOp w) (fun j => F.read (x j) (h j) r) := by
    funext i; simp only [CopyFormula.read,piOp]; cases F.slot r i <;> rfl
  exact eqn ▸ cl () _ (fun j => rows j r)

theorem boundaryRelation_closed {net : J → Table (I ⊕ H) B} {D : Domains (I ⊕ H) B}
    {u : ∀ v, Op (DomainAt D v) k} (cl : ∀ r, (net r).CompatibleOn D u) :
    IsSubuniverse (singleAlg (piOp (fun i => u (.inl i)))) (boundaryRelation net D) := by
  intro s x hx
  choose h rows using hx
  let v (j : Fin k) : DomainAssignment D := fun t => Sum.rec (x j) (h j) t
  have good (j) : v j ∈ tableSolutions net D := by
    have e : (fun t => (v j t).val) = Sum.elim (fun i => (x j i).val) (fun i => (h j i).val) :=
      funext (Sum.rec (fun _ => rfl) (fun _ => rfl))
    change ∀ r, (net r).Satisfied (fun t => (v j t).val)
    rw [e]; exact rows j
  have all := tableSolutions_closed cl () v good
  apply (boundaryRelation_iff _).mpr
  exact ⟨fun t => (u t (fun j => v j t)).val,⟨fun t => (u t _).property,all⟩,fun _ => rfl⟩

/-- Every literal copy formula on the boundary is rectangular when the
prime quotients separate points on the exposed domains. The private domains
only require compatible operations. -/
theorem copy_subnetwork_rectangular_of_linear_boundary {net : J → Table (I ⊕ H) B} {D : Domains (I ⊕ H) B}
    {u : ∀ v, Op (DomainAt D v) (m+2)} (cl : ∀ r, (net r).CompatibleOn D u)
    (idem : ∀ i, Idempotent (u (.inl i)))
    (sep : ∀ i a b, (primeKernel (u (.inl i))).r a b → a = b) (F : CopyFormula I) (cut : Set I) :
    cornerExtension cut (F.defines (boundaryRelation net D)) = F.defines (boundaryRelation net D) := by
  apply Set.Subset.antisymm _ (cornerExtension_contains ..)
  intro x hx
  obtain ⟨z,hz,eqn⟩ := cornerExtension_lifts_primeKernel idem (F.defines_closed (boundaryRelation_closed cl)) hx
  exact (funext fun i => sep i _ _ (eqn i)) ▸ hz

end ZhukCSP
