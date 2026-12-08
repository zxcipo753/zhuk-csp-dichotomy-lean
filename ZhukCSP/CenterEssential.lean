import ZhukCSP.Central
import Mathlib.Tactic.FinCases

namespace ZhukCSP

def generated (M : Alg S A) (G : Set A) : Set A :=
  {a | ∃ t : Term S G, t.eval M Subtype.val = a}

theorem generated_contains (M : Alg S A) (G : Set A) : G ⊆ generated M G :=
  fun a h => ⟨.var ⟨a,h⟩,rfl⟩

theorem generated_closed (M : Alg S A) (G : Set A) : IsSubuniverse M (generated M G) := by
  intro s x hx; choose t ht using hx
  exact ⟨.app s t,congrArg (M.op s) (funext ht)⟩

theorem generated_le {M : Alg S A} {G U : Set A} (hU : IsSubuniverse M U) (h : G ⊆ U) :
    generated M G ⊆ U := by
  rintro _ ⟨t,rfl⟩; exact term_closed hU t _ (fun i => h i.property)

def crossGenerators (C : Set A) (b : A) : Set (A × A) :=
  {p | (p.1 ∈ C ∨ p.1 = b) ∧ (p.2 ∈ C ∨ p.2 = b) ∧ (p.1 ∈ C ∨ p.2 ∈ C)}

/-- A center separates an outside diagonal point from the subalgebra generated
by the three arms of its cross. A diagonal term would give a binary absorber
in the witness algebra, namely the proper fiber of the outside point. -/
theorem central_cross_excludes [Finite A] {w : Op A m} {C : Set A} (hc : IsCentral w C)
    {b : A} (hb : b ∉ C) :
    (b,b) ∉ generated ((singleAlg w).prod (singleAlg w)) (crossGenerators C b) := by
  classical
  rintro ⟨t,ht⟩
  obtain ⟨hw,K,_,_,u,R,hu,sd,hr,free,eqn⟩ := hc
  let F : Set K := {z | R b z}
  have proj₁ : AlgHom ((singleAlg w).prod (singleAlg w)) (singleAlg w) Prod.fst := fun _ _ => rfl
  have proj₂ : AlgHom ((singleAlg w).prod (singleAlg w)) (singleAlg w) Prod.snd := fun _ _ => rfl
  have e₁ := (hom_term proj₁ t Subtype.val).symm.trans (congrArg Prod.fst ht)
  have e₂ := (hom_term proj₂ t Subtype.val).symm.trans (congrArg Prod.snd ht)
  change _ = b at e₁ e₂
  let label (p : crossGenerators C b) : Fin 2 := if p.val.1 = b then 0 else 1
  have sub : IsSubuniverse (singleAlg u) F := by
    intro s x h
    have he := hr s (fun _ => b) x h
    change R (w (fun _ => b)) (u x) at he
    rwa [hw.1.2.1 b] at he
  have absorb : BinaryAbsorbs (singleAlg u) F := by
    refine ⟨by decide,Set.subset_univ _,sub,fun _ _ _ => Set.mem_univ _,t.subst (fun i => .var (label i)),?_⟩
    intro x j _ hx; rw [Term.eval_subst]
    fin_cases j
    · change R b (t.eval (singleAlg u) (fun p => x (label p)))
      nth_rw 1 [← e₂]; apply compatible_term hr; intro p
      by_cases e : p.val.2 ∈ C
      · exact (eqn _).mp e _
      · have e' := p.property.2.1.resolve_left e
        have h₁ := p.property.2.2.resolve_right e
        have k : p.val.1 ≠ b := fun he => hb (he ▸ h₁)
        change R p.val.2 (x (label p))
        rw [e',show label p = 1 from ite_eq_right k]; exact hx 1 (by decide)
    · change R b (t.eval (singleAlg u) (fun p => x (label p)))
      nth_rw 1 [← e₁]; apply compatible_term hr; intro p
      by_cases e : p.val.1 ∈ C
      · exact (eqn _).mp e _
      · have k := p.property.1.resolve_left e
        change R p.val.1 (x (label p))
        have hl : label p = 0 := ite_eq_left k
        rw [hl,k]; exact hx 0 (by decide)
  have full := free F absorb (sd.1 b)
  exact hb ((eqn b).mpr (fun k => (show k ∈ F from full.symm ▸ Set.mem_univ _)))

/-- A relation with two end coordinates and a finite indexed middle block.
Deleting any one membership requirement makes the intersection feasible. -/
structure EssentialBlock (w : Op A m) (C : Set A) (I : Type) where
  rel : A → (I → A) → A → Prop
  closed : ∀ x (y : Fin m → I → A) z, (∀ i, rel (x i) (y i) (z i)) →
    rel (w x) (fun j => w (fun i => y i j)) (w z)
  miss : ∀ x y z, rel x y z → x ∈ C → (∀ i, y i ∈ C) → z ∉ C
  leftHit : ∃ x y z, rel x y z ∧ (∀ i, y i ∈ C) ∧ z ∈ C
  rightHit : ∃ x y z, rel x y z ∧ x ∈ C ∧ ∀ i, y i ∈ C
  middleHit : ∀ j, ∃ x y z, rel x y z ∧ x ∈ C ∧ z ∈ C ∧ ∀ i, i ≠ j → y i ∈ C

/-- Doubling the middle block of an essential relation (Zhuk 7.10, equal centers).
Choose an exceptional endpoint minimizing the subalgebra it generates with C.
This implements the minimality step without minimizing the entire relation. -/
theorem EssentialBlock.double [Fintype A] {w : Op A m} {C : Set A} (hc : IsCentral w C)
    {I : Type} (r : EssentialBlock w C I) : Nonempty (EssentialBlock w C (I ⊕ I)) := by
  classical
  let M := singleAlg w
  let E : Set A := {z | ∃ x y, r.rel x y z ∧ x ∈ C ∧ ∀ j, y j ∈ C}
  let K (z : A) := generated M (insert z C)
  obtain ⟨x₀,y₀,z₀,h₀,hx₀,hy₀⟩ := r.rightHit
  have : Nonempty E := ⟨⟨z₀,x₀,y₀,h₀,hx₀,hy₀⟩⟩
  obtain ⟨b,hmin⟩ := Finite.exists_min (fun z : E => (K z).toFinset.card)
  obtain ⟨xb,yb,hrb,hxb,hyb⟩ := b.property
  have nb : b.val ∉ C := r.miss _ _ _ hrb hxb hyb
  have incl (z : A) : C ⊆ K z := fun a ha => generated_contains _ _ (Set.mem_insert_of_mem z ha)
  have self (z : A) : z ∈ K z := generated_contains _ _ (Set.mem_insert _ _)
  have minGen (d : A) (ed : d ∈ E) (hd : d ∈ K b) : K b ⊆ K d := by
    have sub : K d ⊆ K b := generated_le (generated_closed _ _) (Set.insert_subset hd (incl _))
    have eqn := Finset.eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.mpr sub) (hmin ⟨d,ed⟩)
    exact ((Set.toFinset_inj.mp eqn).symm).le
  let G := crossGenerators C b.val
  let P (a d : A) := (a,d) ∈ generated (M.prod M) G
  have symP {a d} (h : P a d) : P d a := by
    obtain ⟨t,he⟩ := h
    let swap (p : G) : G := ⟨p.val.swap,p.property.2.1,p.property.1,p.property.2.2.symm⟩
    have hf : AlgHom (M.prod M) (M.prod M) Prod.swap := fun _ _ => rfl
    exact ⟨t.subst (fun i => .var (swap i)),by rw [Term.eval_subst]; exact
      ((hom_term hf t Subtype.val).symm.trans (congrArg Prod.swap he))⟩
  have col (d : A) : IsSubuniverse M {a | P a d} := by
    intro s x h
    have he := generated_closed (M.prod M) G s (fun i => (x i,d)) h
    change P (w x) (w (fun _ => d)) at he
    rwa [hc.1.1.2.1 d] at he
  have arm {c : A} (hc' : c ∈ C) : K b ⊆ {a | P a c} := by
    apply generated_le (col _)
    rintro a (rfl | ha)
    · exact generated_contains _ _ ⟨Or.inr rfl,Or.inl hc',Or.inr hc'⟩
    · exact generated_contains _ _ ⟨Or.inl ha,Or.inl hc',Or.inr hc'⟩
  have disj (d e) (ed : d ∈ E) (ee : e ∈ E) (kd : d ∈ K b) (ke : e ∈ K b) (p : P d e) : False := by
    have all (d e) (ed : d ∈ E) (kd : d ∈ K b) (ke : e ∈ K b) (p : P d e) : P b e := by
      have sub : K d ⊆ {a | P a e} := generated_le (col e) (Set.insert_subset p (fun c h => symP (arm h ke)))
      exact sub (minGen d ed kd (self _))
    exact central_cross_excludes hc nb (all e b ee ke (self _) (symP (all d e ed kd ke p)))
  let rel (a : A) (t : (I ⊕ I) → A) (d : A) :=
    ∃ u v, r.rel a (t ∘ Sum.inl) u ∧ r.rel d (t ∘ Sum.inr) v ∧ u ∈ K b ∧ v ∈ K b ∧ P u v
  have combine {a u} {y : I → A} (h : r.rel a y u) (cu : u ∈ C) :
      rel a (Sum.elim y yb) xb :=
    ⟨u,b,h,hrb,incl _ cu,self _,symP (arm cu (self _))⟩
  have combine' {a u} {y : I → A} (h : r.rel a y u) (cu : u ∈ C) :
      rel xb (Sum.elim yb y) a :=
    ⟨b,u,hrb,h,self _,incl _ cu,arm cu (self _)⟩
  refine ⟨⟨rel,?_,?_,?_,?_,?_⟩⟩
  · intro a t d h; choose u v hr hs ku kv pp using h
    exact ⟨w u,w v,r.closed _ _ _ hr,r.closed _ _ _ hs,generated_closed M _ () _ ku,
      generated_closed M _ () _ kv,generated_closed (M.prod M) G () (fun i => (u i,v i)) pp⟩
  · rintro a t d ⟨u,v,hr,hs,ku,kv,pp⟩ ca ct cd
    exact disj u v ⟨a,_,hr,ca,fun i => ct (.inl i)⟩ ⟨d,_,hs,cd,fun i => ct (.inr i)⟩ ku kv pp
  · obtain ⟨a,y,u,hr,hy,hu⟩ := r.leftHit
    exact ⟨a,_,xb,combine hr hu,fun j => by cases j <;> first | apply hy | apply hyb,hxb⟩
  · obtain ⟨a,y,u,hr,hy,hu⟩ := r.leftHit
    exact ⟨xb,_,a,combine' hr hu,hxb,fun j => by cases j <;> first | apply hy | apply hyb⟩
  · rintro (i|i) <;> obtain ⟨a,y,u,hr,ca,cu,hy⟩ := r.middleHit i
    · refine ⟨a,_,xb,combine hr cu,ca,hxb,?_⟩
      rintro (j|j) hj
      · exact hy j (fun e => hj (congrArg Sum.inl e))
      · exact hyb _
    · refine ⟨xb,_,a,combine' hr cu,hxb,ca,?_⟩
      rintro (j|j) hj
      · exact hyb _
      · exact hy j (fun e => hj (congrArg Sum.inr e))

/-- Iterated doubling contradicts a finite absorption term once there are enough
different middle coordinates to assign one exceptional position to each input. -/
theorem center_no_essential_triple [Fintype A] {w : Op A m} {C : Set A} (hc : IsCentral w C) :
    IsEmpty (EssentialBlock w C Unit) := by
  classical
  constructor; intro r
  have large (l : Nat) : ∃ (I : Type) (f : Fintype I), l+1 ≤ Fintype.card I ∧ Nonempty (EssentialBlock w C I) := by
    induction l with
    | zero => exact ⟨Unit,inferInstance,by decide,⟨r⟩⟩
    | succ l ih =>
      obtain ⟨I,_,h,⟨q⟩⟩ := ih
      exact ⟨I ⊕ I,inferInstance,by rw [Fintype.card_sum]; omega,q.double hc⟩
  obtain ⟨k,hk,_,sub,_,t,ht⟩ := central_absorbing hc
  obtain ⟨I,_,h,⟨q⟩⟩ := large k
  let e (j : Fin k) := (Fintype.equivFin I).symm (j.castLE (by omega))
  have inj : Function.Injective e := by
    intro j j' he
    exact Fin.ext (congrArg (fun z : Fin (Fintype.card I) => z.val) ((Fintype.equivFin I).symm.injective he))
  choose x y z hr hx hz hy using fun j : Fin k => q.middleHit (e j)
  have block (u : Term (oneOpSig m) (Fin k)) :
      q.rel (u.eval (singleAlg w) x) (fun i => u.eval (singleAlg w) (fun j => y j i))
        (u.eval (singleAlg w) z) := by
    induction u with
    | var j => exact hr j
    | app s args ih => exact q.closed _ _ _ ih
  apply q.miss _ _ _ (block t) (term_closed sub t _ hx) _ (term_closed sub t _ hz)
  intro i
  by_cases he : ∃ j, i = e j
  · obtain ⟨j,rfl⟩ := he
    exact ht _ j (fun _ => Set.mem_univ _) (fun j' hne => hy j' _ (fun eqn => hne (inj eqn.symm)))
  · exact term_closed sub t _ (fun j => hy j i (fun eqn => he ⟨j,eqn⟩))

/-- Zhuk, Corollary 7.10.2. Pack every ternary absorption test into a coordinate
of a finite power. The three projections witness an essential triple if no
single term meets all of the tests. -/
theorem central_ternary_absorbs [Fintype A] {w : Op A m} {C : Set A} (hc : IsCentral w C) :
    TernaryAbsorbs (singleAlg w) C := by
  classical
  refine ⟨by decide,Set.subset_univ _,central_subuniverse hc,fun _ _ _ => Set.mem_univ _,?_⟩
  by_cases ne : C.Nonempty
  · let T := A × C × C
    have : Nonempty T := by obtain ⟨a,ha⟩ := ne; exact ⟨a,⟨a,ha⟩,⟨a,ha⟩⟩
    let u : Op (T → A) m := piOp (fun _ => w)
    let U : Set (T → A) := {x | ∀ i, x i ∈ C}
    have hU : IsCentral u U := central_power hc
    let args (p : T) : Tuple A 3 := ![p.1,p.2.1.val,p.2.2.val]
    let args' (p : T) : Tuple A 3 := ![p.2.1.val,p.1,p.2.2.val]
    let args'' (p : T) : Tuple A 3 := ![p.2.1.val,p.2.2.val,p.1]
    let M := singleAlg w
    let rel (x : T → A) (y : Unit → T → A) (z : T → A) := ∃ t : Term (oneOpSig m) (Fin 3),
      (∀ p, t.eval M (args p) = x p) ∧ (∀ p, t.eval M (args' p) = y () p) ∧ (∀ p, t.eval M (args'' p) = z p)
    by_contra noTerm
    apply (center_no_essential_triple hU).false
    refine ⟨rel,?_,?_,?_,?_,?_⟩
    · intro x y z h; choose t ht ht' ht'' using h
      exact ⟨.app () t,fun p => congrArg w (funext (fun j => ht j p)),
        fun p => congrArg w (funext (fun j => ht' j p)),fun p => congrArg w (funext (fun j => ht'' j p))⟩
    · rintro x y z ⟨t,ht,ht',ht''⟩ hx hy hz
      apply noTerm; refine ⟨t,?_⟩
      intro a j _ ha
      have eta : ![a 0,a 1,a 2] = a := by funext i; fin_cases i <;> rfl
      fin_cases j
      · let p : T := (a 0,⟨a 1,ha 1 (by decide)⟩,⟨a 2,ha 2 (by decide)⟩)
        exact eta ▸ ((ht p).symm ▸ hx p : t.eval M (args p) ∈ C)
      · let p : T := (a 1,⟨a 0,ha 0 (by decide)⟩,⟨a 2,ha 2 (by decide)⟩)
        exact eta ▸ ((ht' p).symm ▸ hy () p : t.eval M (args' p) ∈ C)
      · let p : T := (a 2,⟨a 0,ha 0 (by decide)⟩,⟨a 1,ha 1 (by decide)⟩)
        exact eta ▸ ((ht'' p).symm ▸ hz p : t.eval M (args'' p) ∈ C)
    · exact ⟨_,_,_,⟨.var 0,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,
        fun _ p => p.2.1.property,fun p => p.2.1.property⟩
    · exact ⟨_,_,_,⟨.var 2,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,
        fun p => p.2.2.property,fun _ p => p.2.2.property⟩
    · intro j; exact ⟨_,fun _ p => args' p 1,_,⟨.var 1,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,
        fun p => p.2.1.property,fun p => p.2.2.property,fun i hi => (hi (Subsingleton.elim i j)).elim⟩
  · refine ⟨.var 0,fun x j _ h => ?_⟩
    by_cases e : (0 : Fin 3) = j
    · exact (ne ⟨x 1,h 1 (by subst j; decide)⟩).elim
    · exact h 0 e

end ZhukCSP
