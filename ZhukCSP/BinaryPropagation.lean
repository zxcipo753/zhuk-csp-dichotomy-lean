import ZhukCSP.BridgeSupport
import ZhukCSP.SafeReduction

namespace ZhukCSP

/-- A nonempty relative binary absorbing subuniverse with the specified common
term. The original variable domains can be proper subsets of the carrier. -/
structure BinaryBlock (M : Alg S A) (t : Term S (Fin 2)) (U D : Set A) : Prop where
  inhabited : U.Nonempty
  subset : U ⊆ D
  closed : IsSubuniverse M U
  ambient : IsSubuniverse M D
  absorbs : AbsorbsWith M t U D

theorem full_binary_block {M : Alg S A} (t : Term S (Fin 2)) {D : Set A}
    (ne : D.Nonempty) (cl : IsSubuniverse M D) : BinaryBlock M t D D :=
  ⟨ne,Set.Subset.rfl,cl,cl,fun x _ hx _ => term_closed cl t x hx⟩

/-- Evaluate a term coordinatewise on coherent valid rows, including
constraints in which a variable occurs more than once. -/
theorem valid_rows_term {q : Table V A} {D : Domains V A} {M : V → Alg S A}
    (cl : ∀ s (x : Fin (S.ar s) → Tuple A q.arity), (∀ j, q.Valid D (x j)) →
      q.Valid D (fun i => (M (q.scope i)).op s (fun j => x j i)))
    (t : Term S X) (x : X → Tuple A q.arity) (hx : ∀ j, q.Valid D (x j)) :
    q.Valid D (fun i => t.eval (M (q.scope i)) (fun j => x j i)) := by
  induction t with
  | var j => exact hx j
  | app s ts ih => exact cl s _ ih

/-- Projecting one constraint restricted to a box of common-term absorbers
gives another nonempty absorber with the same term on each of its coordinates. -/
theorem binary_support_block {net : J → Table V A} {D : Domains V A} (one : OneConsistent net D)
    {M : V → Alg S A} {t : Term S (Fin 2)} {U : V → Set A}
    (block : ∀ v, BinaryBlock (M v) t (U v) {a | (v,a) ∈ D}) (r : J) (i : Fin (net r).arity)
    (cl : ∀ s (x : Fin (S.ar s) → Tuple A (net r).arity), (∀ j, (net r).Valid D (x j)) →
      (net r).Valid D (fun l => (M ((net r).scope l)).op s (fun j => x j l))) :
    BinaryBlock (M ((net r).scope i)) t
      {b | ∃ y, (net r).Valid D y ∧ (∀ j, y j ∈ U ((net r).scope j)) ∧ y i = b}
      {b | ((net r).scope i,b) ∈ D} := by
  classical
  let q := net r
  have pick (j : Fin q.arity) : ∃ y, q.Valid D y ∧ y j ∈ U (q.scope j) := by
    obtain ⟨b,hb⟩ := (block (q.scope j)).inhabited
    obtain ⟨y,hy,he⟩ := one _ ((block _).subset hb) r j rfl
    exact ⟨y,hy,he.symm ▸ hb⟩
  obtain ⟨z,hz,_⟩ := pick i
  obtain ⟨y,hy,hu⟩ := binary_absorbing_box (fun j => M (q.scope j)) (fun j => U (q.scope j))
    {x | q.Valid D x} (fun j => {a | (q.scope j,a) ∈ D}) ⟨z,hz⟩ (fun _ h => h.2.1)
    pick cl t (fun j => (block _).absorbs)
  refine ⟨⟨y i,y,hy,hu,rfl⟩,?_,?_,(block _).ambient,?_⟩
  · rintro b ⟨z,hz,_,rfl⟩; exact hz.2.1 i
  · intro s x h; choose z hz hc he using h
    exact ⟨_,cl s z hz,fun j => (block _).closed s _ (fun k => hc k j),congrArg _ (funext he)⟩
  · intro x k hd good
    have lift (j : Fin 2) : ∃ z, q.Valid D z ∧ z i = x j ∧ (j ≠ k → ∀ l, z l ∈ U (q.scope l)) := by
      by_cases eqn : j=k
      · obtain ⟨z,hz,he⟩ := one _ (hd j) r i rfl
        exact ⟨z,hz,he,fun ne => (ne eqn).elim⟩
      · obtain ⟨z,hz,hc,he⟩ := good j eqn
        exact ⟨z,hz,he,fun _ => hc⟩
    choose z hz he good' using lift
    exact ⟨_,valid_rows_term cl t z hz,fun l => (block _).absorbs _ k (fun j => (hz j).2.1 l)
      (fun j ne => good' j ne l),congrArg (t.eval (M (q.scope i))) (funext he)⟩

/-- Binary case of Zhuk 9.2 and the common-term refinement of 9.3.
Choose minimal nonempty absorbers below the prescribed blocks separately.
Every local support projection is again such an absorber, so minimality
forces the resulting network to be 1-consistent. -/
theorem minimal_binary_reduction [Fintype A] {net : J → Table V A} {D : Domains V A}
    (one : OneConsistent net D) {M : V → Alg S A} {t : Term S (Fin 2)} {U : V → Set A}
    (block : ∀ v, BinaryBlock (M v) t (U v) {a | (v,a) ∈ D})
    (cl : ∀ r s (x : Fin (S.ar s) → Tuple A (net r).arity), (∀ j, (net r).Valid D (x j)) →
      (net r).Valid D (fun i => (M ((net r).scope i)).op s (fun j => x j i))) :
    ∃ C : V → Set A, (∀ v, C v ⊆ U v ∧ Minimal
      (fun P => BinaryBlock (M v) t P {a | (v,a) ∈ D}) (C v)) ∧ OneConsistent net (restrictDomains D C) := by
  classical
  choose C sub min using fun v => exists_minimal_subset (P := fun P => BinaryBlock (M v) t P {a | (v,a) ∈ D}) (block v)
  refine ⟨C,fun v => ⟨sub v,min v⟩,?_⟩
  rintro ⟨v,a⟩ ha r i eqn
  change (net r).scope i = v at eqn; subst v
  have inside := (Finset.mem_filter.mp ha).2
  have hp := binary_support_block one (fun v => (min v).1) r i (cl r)
  have le : {b | ∃ y, (net r).Valid D y ∧ (∀ j, y j ∈ C ((net r).scope j)) ∧ y i = b} ⊆
      C ((net r).scope i) := by rintro _ ⟨z,_,hz,rfl⟩; exact hz i
  obtain ⟨z,hz,hc,he⟩ := (min _).2 hp le inside
  exact ⟨z,⟨hz.1,fun j => Finset.mem_filter.mpr ⟨hz.2.1 j,hc j⟩,hz.2.2⟩,he⟩

/-- A specified binary absorber at one variable extends to a 1-consistent
simultaneous binary reduction (Zhuk 9.2, first assertion). -/
theorem extend_binary_block [Fintype A] {net : J → Table V A} {D : Domains V A}
    (one : OneConsistent net D) {M : V → Alg S A} {t : Term S (Fin 2)} (v : V) {B : Set A}
    (block : BinaryBlock (M v) t B {a | (v,a) ∈ D})
    (nonempty : ∀ z, ∃ a, (z,a) ∈ D) (domains : ∀ z, IsSubuniverse (M z) {a | (z,a) ∈ D})
    (cl : ∀ r s (x : Fin (S.ar s) → Tuple A (net r).arity), (∀ j, (net r).Valid D (x j)) →
      (net r).Valid D (fun i => (M ((net r).scope i)).op s (fun j => x j i))) :
    ∃ C : V → Set A, C v ⊆ B ∧ (∀ z, BinaryBlock (M z) t (C z) {a | (z,a) ∈ D}) ∧
      OneConsistent net (restrictDomains D C) := by
  classical
  let U (z : V) : Set A := if z = v then B else {a | (z,a) ∈ D}
  have all (z : V) : BinaryBlock (M z) t (U z) {a | (z,a) ∈ D} := by
    by_cases eqn : z = v
    · subst z; simpa [U] using block
    · rw [show U z = {a | (z,a) ∈ D} from ite_eq_right eqn]
      exact full_binary_block (D := {a | (z,a) ∈ D}) t (nonempty z) (domains z)
  obtain ⟨C,h,oc⟩ := minimal_binary_reduction one all cl
  exact ⟨C,by simpa [U] using (h v).1,fun z => (h z).2.1,oc⟩

end ZhukCSP
