import ZhukCSP.FreeLabelPowers

namespace ZhukCSP.Simplified

variable {Q X : StrategyCarrier m}

/-- One representative per label, all in the same congruence class. -/
def ClassLift (R : Q → X → Prop) (K : Congruence (algebra X)) (U : Set X) :=
  ∃ w : Q → X, (∀ q, w q ∈ U ∧ R q (w q)) ∧ ∀ i j, K.r (w i) (w j)

theorem ClassLift.mono {R : Q → X → Prop} {K U V} (h : ClassLift R K U) (le : U ⊆ V) :
    ClassLift R K V := by
  obtain ⟨w,ok,same⟩ := h
  exact ⟨w,fun q => ⟨le (ok q).1,(ok q).2⟩,same⟩

/-- The common-neighbor assertion of Lemma 72. The right projection can first
be restricted to any chosen parent and need not itself be free. -/
theorem common_neighbor_of_pairs [Nonempty Q] {R : Q → X → Prop} (free : BACFree Q)
    (cl : Compatible (algebra Q) (algebra X) R) (pairs : ∀ a b, Shared R a b) : ∃ x, ∀ a, R a x := by
  classical
  let good (U : Set Q) := ∀ a, ∃ b, R a b ∧ ∀ u ∈ U, R u b
  let c : Q := Classical.choice inferInstance
  have seed : good {c} := by
    intro a; obtain ⟨b,h,g⟩ := pairs a c; exact ⟨b,h,by simpa using g⟩
  obtain ⟨U,sub,maximal⟩ := Finite.exists_le_maximal seed
  let P (a d : Q) := ∃ b, R a b ∧ R d b ∧ ∀ u ∈ U, R u b
  have diag (a : Q) : P a a := by obtain ⟨b,h,g⟩ := maximal.1 a; exact ⟨b,h,h,g⟩
  have cen : IsCentral Q.op U := by
    refine ⟨Q.special,Q,inferInstance,inferInstance,Q.op,P,Q.special,
      ⟨fun a => ⟨a,diag a⟩,fun a => ⟨a,diag a⟩⟩,?_,free.1,?_⟩
    · intro s x y h; choose b hx hy hu using h
      refine ⟨X.op b,cl s x b hx,cl s y b hy,fun u mem => ?_⟩
      have e := cl s (fun _ => u) b (fun j => hu j u mem)
      change R (Q.op (fun _ => u)) (X.op b) at e
      rwa [Q.special.1.2.1] at e
    · intro a; constructor
      · intro ha d; obtain ⟨b,hd,g⟩ := maximal.1 d; exact ⟨b,g a ha,hd,g⟩
      · intro h
        have larger : good (insert a U) := by
          intro d; obtain ⟨b,ha,hd,g⟩ := h d
          exact ⟨b,hd,fun z hz => hz.elim (fun e => e ▸ ha) (g z)⟩
        exact maximal.2 larger (Set.subset_insert _ _) (Set.mem_insert _ _)
  have all := free.relational U cen ⟨c,sub (Set.mem_singleton _)⟩
  obtain ⟨b,_,hb⟩ := maximal.1 c
  exact ⟨b,fun a => hb a (all.symm ▸ Set.mem_univ _)⟩

/-- The common-class form of Lemma 76. A pair outside the target kernel in K
gives one K-class containing representatives for the entire parent quotient. -/
theorem ambient_class_lift (F : Factor X) (B : Subalg X) (K : Congruence (algebra X))
    (star : ∀ x ∈ B.elts, ∀ y ∈ B.elts,
      congruenceStar (equalityCongruence (algebra F.target)) (F.map x) (F.map y))
    (free : BACFree (B.image F.hom).alg) (off : ∃ x y, K.r x y ∧ F.map x ≠ F.map y) :
    ClassLift (fun q : (B.image F.hom).alg => fun x => F.map x = q.val) K Set.univ := by
  let P (u v : F.target) := ∃ x y, F.map x = u ∧ F.map y = v ∧ K.r x y
  have extn : StrictExtension (equalityCongruence (algebra F.target)) P := {
    closed := by
      intro s u v e; choose x y ex ey rel using e
      exact ⟨X.op x,X.op y,(F.hom s x).trans (congrArg F.target.op (funext ex)),
        (F.hom s y).trans (congrArg F.target.op (funext ey)),K.compat s x y rel⟩
    stable := fun e e' h => e ▸ e' ▸ h
    contains := by rintro u _ rfl; obtain ⟨x,rfl⟩ := F.onto u; exact ⟨x,x,rfl,rfl,K.refl x⟩
    strict := by obtain ⟨x,y,xy,ne⟩ := off; exact ⟨_,_,⟨x,y,rfl,rfl,xy⟩,ne⟩ }
  let L := (B.image F.hom).alg
  let _ : Nonempty L := (B.image F.hom).live.to_subtype
  let R (q : L) (a : X) := ∃ x, F.map x = q.val ∧ K.r x a
  have comp : Compatible (algebra L) (algebra X) R := by
    intro s qs as h; choose x ex hx using h
    exact ⟨X.op x,(F.hom s x).trans (congrArg F.target.op (funext ex)),K.compat s _ _ hx⟩
  have pairs (q r : L) : Shared R q r := by
    obtain ⟨a,ha,ea⟩ := q.property
    obtain ⟨b,hb,eb⟩ := r.property
    obtain ⟨x,y,hx,hy,rel⟩ := star a ha b hb P extn
    exact ⟨y,⟨x,hx.trans ea,rel⟩,⟨y,hy.trans eb,K.refl y⟩⟩
  obtain ⟨a,all⟩ := common_neighbor_of_pairs free comp pairs
  choose w eqn hw using all
  exact ⟨w,fun q => ⟨trivial,eqn q⟩,fun i j => K.trans (hw i) (K.symm (hw j))⟩

end ZhukCSP.Simplified

