import ZhukCSP.PolyComplete
import Mathlib.Tactic.FinCases

namespace ZhukCSP

def TripleCompatible (w : Op A m) (v : Op B m) (u : Op C m) (R : A → B → C → Prop) :=
  ∀ x y z, (∀ i, R (x i) (y i) (z i)) → R (w x) (v y) (u z)

private theorem full_of_row [Fintype A] [Fintype B] [Nonempty B] {w : Op A m} {v : Op B m}
    (hw : SpecialWNU w) (hv : SpecialWNU v) (cf : CenterFree w) (bf : BinaryFree (singleAlg v))
    {R : A → B → Prop} (hr : Compatible (singleAlg w) (singleAlg v) R) (sd : Subdirect R)
    (h : ∃ a, ∀ b, R a b) : ∀ a b, R a b := by
  have he := cf {a | ∀ b, R a b} ⟨hw,B,inferInstance,inferInstance,v,R,hv,sd,hr,bf,fun _ => Iff.rfl⟩ h
  exact fun a => (show a ∈ {a | ∀ b, R a b} from he.symm ▸ Set.mem_univ _)

private theorem triple_function_or_full [Fintype A] [Fintype B] [Fintype C] [Nonempty B] [Nonempty C]
    {w : Op A m} {v : Op B m} {u : Op C m} (hw : SpecialWNU w) (hv : SpecialWNU v) (hu : SpecialWNU u)
    (cw : CenterFree w) (cv : CenterFree v) (fv : BinaryFree (singleAlg v)) (fu : BinaryFree (singleAlg u))
    (pu : PolynomiallyComplete (singleAlg u)) {R : A → B → C → Prop} (hr : TripleCompatible w v u R)
    (ab : ∀ a b, ∃ c, R a b c) (ac : ∀ a c, ∃ b, R a b c) (bc : ∀ b c, ∃ a, R a b c) :
    (∀ a b, ∃! c, R a b c) ∨ ∀ a b c, R a b c := by
  let Q (c : C) (p : A × B) := R p.1 p.2 c
  have qr : Compatible (singleAlg u) (singleAlg (prodOp w v)) Q :=
    fun _ x y h => hr _ _ _ h
  have sd : Subdirect Q := ⟨fun c => by obtain ⟨a,h⟩ := bc (Classical.choice inferInstance) c; exact ⟨(a,Classical.choice inferInstance),h⟩,
    fun p => ab p.1 p.2⟩
  rcases pc_subdirect_fibers pu qr sd with un | ⟨⟨a,b⟩,row⟩
  · exact Or.inl (fun a b => un (a,b))
  · have pinned : Compatible (singleAlg v) (singleAlg u) (R a) := by
      intro s x y h; have hh := hr (fun _ => a) x y h; rwa [hw.1.2.1] at hh
    have all := full_of_row hv hu cv fu pinned ⟨ab a,ac a⟩ ⟨b,row⟩
    have total := full_of_row (R := fun a (p : B × C) => R a p.1 p.2) hw (special_wnu_prod hv hu)
      cw (binaryFree_prod hv.1.2.1 hu.1.2.1 fv fu) (fun _ x y h => hr _ _ _ h)
      ⟨fun a => by obtain ⟨c,h⟩ := ab a (Classical.choice inferInstance); exact ⟨(Classical.choice inferInstance,c),h⟩,fun p => bc p.1 p.2⟩
      ⟨a,fun p => all p.1 p.2⟩
    exact Or.inr (fun a b c => total a (b,c))

/-- The four-corner relation of Zhuk 7.13. For two PC output coordinates,
full pair projections already imply the full triple under the stated exclusions. -/
theorem pc_triple_full [Fintype A] [Fintype B] [Fintype C] [Nonempty B] [Nonempty C]
    {w : Op A m} {v : Op B m} {u : Op C m} (hw : SpecialWNU w) (hv : SpecialWNU v) (hu : SpecialWNU u)
    (cw : CenterFree w) (cv : CenterFree v) (cu : CenterFree u)
    (fv : BinaryFree (singleAlg v)) (fu : BinaryFree (singleAlg u))
    (pv : PolynomiallyComplete (singleAlg v)) (pu : PolynomiallyComplete (singleAlg u))
    {R : A → B → C → Prop} (hr : TripleCompatible w v u R)
    (ab : ∀ a b, ∃ c, R a b c) (ac : ∀ a c, ∃ b, R a b c) (bc : ∀ b c, ∃ a, R a b c) :
    ∀ a b c, R a b c := by
  classical
  rcases triple_function_or_full hw hv hu cw cv fv fu pu hr ab ac bc with uc | h
  case inr => exact h
  rcases triple_function_or_full (R := fun a c b => R a b c) hw hu hv cw cu fu fv pv
      (fun x y z h => hr x z y h) ac ab (fun c b => bc b c) with ub | h
  case inr => exact fun a b c => h a c b
  let P : Set (Tuple C 4) := {z | ∃ a a' b b', R a b (z 0) ∧ R a b' (z 1) ∧ R a' b (z 2) ∧ R a' b' (z 3)}
  have sub : PowerClosed (singleAlg u) P := by
    intro s z h; choose a a' b b' h0 h1 h2 h3 using h
    exact ⟨w a,w a',v b,v b',hr _ _ _ h0,hr _ _ _ h1,hr _ _ _ h2,hr _ _ _ h3⟩
  let b₀ : B := Classical.choice inferInstance
  have diag (c : C) : (fun _ => c) ∈ P := by
    obtain ⟨a,h⟩ := bc b₀ c; exact ⟨a,a,b₀,b₀,h,h,h,h⟩
  intro a b c; obtain ⟨d,hd⟩ := ab a b
  by_cases eqn : c = d
  · exact eqn.symm ▸ hd
  have row : ![c,c,d,d] ∈ P := by
    obtain ⟨x,hx⟩ := bc b₀ c; obtain ⟨y,hy⟩ := bc b₀ d; exact ⟨x,y,b₀,b₀,hx,hx,hy,hy⟩
  have col : ![c,d,c,d] ∈ P := by
    obtain ⟨x,hx⟩ := ac a c; obtain ⟨y,hy⟩ := ac a d; exact ⟨a,a,x,y,hx,hy,hx,hy⟩
  have target : ![c,c,c,d] ∈ P := by
    apply (pc_diagonal_power pu sub diag _).mpr
    intro i j h; have e := h _ row; have f := h _ col
    fin_cases i <;> fin_cases j <;> first | rfl | exact e | exact f
  obtain ⟨x,y,k,l,h0,h1,h2,h3⟩ := target
  have kl := (ub x c).unique h0 h1
  subst l; exact (eqn ((uc y k).unique h2 h3)).elim

theorem central_preimage_meets [Finite A] [Finite B] {w : Op A m} {v : Op B m}
    (hw : SpecialWNU w) {f : A → B} (hf : AlgHom (singleAlg w) (singleAlg v) f)
    {C : Set B} (hc : IsCentral v C) (hit : (f ⁻¹' C).Nonempty) : IsCentral w (f ⁻¹' C) := by
  obtain ⟨_,K,_,_,u,R,hu,sd,hr,free,eqn⟩ := hc
  obtain ⟨a,ha⟩ := hit
  exact ⟨hw,K,inferInstance,inferInstance,u,fun x k => R (f x) k,hu,
    ⟨fun x => sd.1 _,fun b => ⟨a,(eqn _).mp ha b⟩⟩,fun s x y h => by
      change R (f (w x)) (u y); rw [show f (w x) = v (f ∘ x) from hf () x]; exact hr s _ _ h,free,fun x => eqn _⟩

theorem centerFree_pi {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]
    {w : ∀ i, Op (A i) m} (hw : ∀ i, SpecialWNU (w i)) (free : ∀ i, CenterFree (w i)) :
    CenterFree (piOp w) := by
  classical
  intro U hU ⟨z,hz⟩
  apply Set.eq_univ_iff_forall.mpr; intro x
  have ch (a : ∀ j, A j) (ha : a ∈ U) (i : I) : Function.update a i (x i) ∈ U := by
    let f := Function.update a i
    have hf : AlgHom (singleAlg (w i)) (singleAlg (piOp w)) f := by
      intro s y; funext j; by_cases e : j = i
      · subst j; simp [f,singleAlg,piOp,Function.comp_def]
      · simp [f,singleAlg,piOp,Function.comp_def,Function.update_of_ne e]
        exact ((hw j).1.2.1 _).symm
    have hit : (f ⁻¹' U).Nonempty := ⟨a i,by change Function.update a i (a i) ∈ U; simpa using ha⟩
    have eqn := free i _ (central_preimage_meets (hw i) hf hU hit) hit
    exact (show x i ∈ f ⁻¹' U from eqn.symm ▸ Set.mem_univ _)
  have enough (F : Finset I) : ∃ y ∈ U, ∀ i ∈ F, y i = x i := by
    induction F using Finset.induction_on with
    | empty => exact ⟨z,hz,by simp⟩
    | insert i F _ ih =>
      obtain ⟨y,hy,h⟩ := ih; refine ⟨_,ch y hy i,?_⟩
      intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj
      · simp
      · by_cases e : j = i
        · subst j; simp
        · rw [Function.update_of_ne e]; exact h j hj
  obtain ⟨y,hy,h⟩ := enough Finset.univ
  exact funext (fun i => h i (Finset.mem_univ _)) ▸ hy

/-- Zhuk 7.13. At most one factor may fail polynomial completeness. The binary
projections determine the relation, and every non-full projection determines
a PC coordinate uniquely by pc_subdirect_function_or_full. -/
theorem pc_subdirect_decomposition {I : Type} [Fintype I] {A : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {w : ∀ i, Op (A i) m}
    (hw : ∀ i, SpecialWNU (w i)) (cf : ∀ i, CenterFree (w i))
    (bf : ∀ i, BinaryFree (singleAlg (w i)))
    (oneException : ∀ i j : I, i ≠ j → PolynomiallyComplete (singleAlg (w i)) ∨ PolynomiallyComplete (singleAlg (w j)))
    {R : Set ((i : I) → A i)} (sub : IsSubuniverse (singleAlg (piOp w)) R) (ne : R.Nonempty)
    (sd : ∀ i a, ∃ z ∈ R, z i = a) (x : ∀ i, A i) :
    x ∈ R ↔ ∀ i j, ∃ z ∈ R, z i = x i ∧ z j = x j := by
  classical
  constructor
  · exact fun h i j => ⟨x,h,rfl,rfl⟩
  intro pairs
  let P (i j : I) (a : A i) (b : A j) := ∃ z ∈ R, z i = a ∧ z j = b
  let PC (i : I) := PolynomiallyComplete (singleAlg (w i))
  have solve (F : Finset I) : ∀ y : ∀ i, A i, (∀ i ∈ F, ∀ j ∈ F, P i j (y i) (y j)) →
      ∃ z ∈ R, ∀ i ∈ F, z i = y i := by
    induction F using Finset.strongInductionOn with
    | _ F ih =>
      intro y can
      by_cases all : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ a b, P i j a b
      case neg =>
        have bad : ∃ i ∈ F, ∃ j ∈ F, i ≠ j ∧ PC j ∧ ∃ a b, ¬ P i j a b := by
          push Not at all; obtain ⟨i,hi,j,hj,nij,a,b,miss⟩ := all
          rcases oneException i j nij with pi | pj
          · exact ⟨j,hj,i,hi,nij.symm,pi,b,a,fun ⟨z,hz,h1,h2⟩ => miss ⟨z,hz,h2,h1⟩⟩
          · exact ⟨i,hi,j,hj,nij,pj,a,b,miss⟩
        obtain ⟨i,hi,j,hj,nij,pj,a,b,miss⟩ := bad
        have compat : Compatible (singleAlg (w i)) (singleAlg (w j)) (P i j) := by
          intro s u v h; choose z hz hu hv using h
          exact ⟨piOp w z,sub s _ hz,congrArg (w i) (funext hu),congrArg (w j) (funext hv)⟩
        have onto : Subdirect (P i j) :=
          ⟨fun a => by obtain ⟨z,hz,h⟩ := sd i a; exact ⟨_,z,hz,h,rfl⟩,
           fun b => by obtain ⟨z,hz,h⟩ := sd j b; exact ⟨_,z,hz,rfl,h⟩⟩
        have unique := (pc_subdirect_function_or_full (hw i) (hw j) (cf i) (bf j) pj compat onto).resolve_right
          (fun f => miss (f a b))
        obtain ⟨z,hz,h⟩ := ih (F.erase j) (Finset.erase_ssubset hj) y (fun k hk l hl =>
          can k (Finset.mem_of_mem_erase hk) l (Finset.mem_of_mem_erase hl))
        refine ⟨z,hz,fun k hk => ?_⟩
        by_cases e : k = j
        · subst k; exact (unique (y i)).unique ⟨z,hz,h i (Finset.mem_erase.mpr ⟨nij,hi⟩),rfl⟩ (can i hi j hj)
        · exact h k (Finset.mem_erase.mpr ⟨e,hk⟩)
      have proper (G : Finset I) (hg : G ⊂ F) (z : ∀ i, A i) : ∃ t ∈ R, ∀ i ∈ G, t i = z i := by
        apply ih G hg z; intro i hi j hj
        by_cases e : i=j
        · subst j; obtain ⟨u,hu,he⟩ := sd i (z i); exact ⟨u,hu,he,he⟩
        · exact all i (Finset.mem_of_subset hg.subset hi) j (Finset.mem_of_subset hg.subset hj) e _ _
      by_cases small : ∃ i ∈ F, ∃ j ∈ F, i ≠ j
      case neg =>
        by_cases hn : F.Nonempty
        · obtain ⟨i,hi⟩ := hn; obtain ⟨z,hz,h⟩ := sd i (y i)
          refine ⟨z,hz,fun k hk => ?_⟩
          have eqn : k=i := by by_contra e; exact small ⟨k,hk,i,hi,e⟩
          subst k; exact h
        · exact ne.imp (fun z hz => ⟨hz,fun i hi => (hn ⟨i,hi⟩).elim⟩)
      have select : ∃ i ∈ F, ∃ j ∈ F, i ≠ j ∧ ((∃ k ∈ F, k ≠ i ∧ k ≠ j) → PC i ∧ PC j) := by
        by_cases pp : ∃ i ∈ F, ∃ j ∈ F, i ≠ j ∧ PC i ∧ PC j
        · obtain ⟨i,hi,j,hj,nij,h⟩ := pp; exact ⟨i,hi,j,hj,nij,fun _ => h⟩
        · obtain ⟨i,hi,j,hj,nij⟩ := small
          refine ⟨i,hi,j,hj,nij,?_⟩; rintro ⟨k,hk,ki,kj⟩; exfalso; apply pp
          rcases oneException i j nij with pi | pj
          · rcases oneException k j kj with pk | pj
            · exact ⟨k,hk,i,hi,ki,pk,pi⟩
            · exact ⟨i,hi,j,hj,nij,pi,pj⟩
          · rcases oneException k i ki with pk | pi
            · exact ⟨k,hk,j,hj,kj,pk,pj⟩
            · exact ⟨i,hi,j,hj,nij,pi,pj⟩
      obtain ⟨i,hi,j,hj,nij,both⟩ := select
      let K := {l : I // l ∈ F ∧ l ≠ i ∧ l ≠ j}
      by_cases hn : Nonempty K
      case neg =>
        obtain ⟨z,hz,h1,h2⟩ := can i hi j hj
        refine ⟨z,hz,fun k hk => ?_⟩; by_cases e : k=i
        · subst k; exact h1
        · by_cases e' : k=j
          · subst k; exact h2
          · exact (hn ⟨⟨k,hk,e,e'⟩⟩).elim
      obtain ⟨pi,pj⟩ := both (hn.elim (fun k => ⟨k.val,k.property⟩))
      let W := (k : K) → A k.val
      let ops (k : K) := w k.val
      let Q (v : W) (a : A i) (b : A j) := ∃ z ∈ R, (∀ k : K, z k.val = v k) ∧ z i = a ∧ z j = b
      have qc : TripleCompatible (piOp ops) (w i) (w j) Q := by
        intro u v l h; choose z hz hu hv hl using h
        refine ⟨piOp w z,sub () _ hz,fun k => congrArg (w k.val) (funext (fun d => hu d k)),
          congrArg (w i) (funext hv),congrArg (w j) (funext hl)⟩
      let extend (v : W) (a : A i) (b : A j) := Function.update
        (Function.update (fun k => if h : k ∈ F ∧ k ≠ i ∧ k ≠ j then v ⟨k,h⟩ else y k) i a) j b
      have ex (v : W) (a : A i) (b : A j) (k : K) : extend v a b k.val = v k := by
        simp [extend,k.property]; rfl
      have qi (v : W) (a : A i) : ∃ b, Q v a b := by
        let b := y j
        obtain ⟨z,hz,h⟩ := proper _ (Finset.erase_ssubset hj) (extend v a b)
        exact ⟨_,z,hz,fun k => (h _ (Finset.mem_erase.mpr ⟨k.property.2.2,k.property.1⟩)).trans (ex ..),
          by simpa [extend,Function.update_of_ne nij] using h i (Finset.mem_erase.mpr ⟨nij,hi⟩),rfl⟩
      have qj (v : W) (b : A j) : ∃ a, Q v a b := by
        let a := y i
        obtain ⟨z,hz,h⟩ := proper _ (Finset.erase_ssubset hi) (extend v a b)
        exact ⟨_,z,hz,fun k => (h _ (Finset.mem_erase.mpr ⟨k.property.2.1,k.property.1⟩)).trans (ex ..),
          rfl,by simpa [extend] using h j (Finset.mem_erase.mpr ⟨nij.symm,hj⟩)⟩
      have qij (a b) : ∃ v, Q v a b := by
        obtain ⟨z,hz,h1,h2⟩ := all i hi j hj nij a b
        exact ⟨_,z,hz,fun _ => rfl,h1,h2⟩
      obtain ⟨z,hz,h,h1,h2⟩ := pc_triple_full (special_wnu_pi (fun k : K => hw k.val)) (hw i) (hw j)
        (centerFree_pi (fun k : K => hw k.val) (fun k => cf k.val)) (cf i) (cf j)
        (bf i) (bf j) pi pj qc qi qj qij (fun k => y k.val) (y i) (y j)
      refine ⟨z,hz,fun k hk => ?_⟩; by_cases e : k=i
      · subst k; exact h1
      · by_cases e' : k=j
        · subst k; exact h2
        · exact h ⟨k,hk,e,e'⟩
  obtain ⟨z,hz,h⟩ := solve Finset.univ x (fun i _ j _ => pairs i j)
  exact funext (fun i => h i (Finset.mem_univ _)) ▸ hz

end ZhukCSP
