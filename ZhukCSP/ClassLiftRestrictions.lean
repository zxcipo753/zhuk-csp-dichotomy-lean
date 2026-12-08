import ZhukCSP.CommonClassLifts

namespace ZhukCSP.Simplified

variable {Q X : StrategyCarrier m} [Nonempty Q] {R : Q → X → Prop} {K : Congruence (algebra X)}

def LabelRow (R : Q → X → Prop) (K : Congruence (algebra X)) (E : Subalg X)
    (v : Q → Q) (w : Q → X) :=
  (∀ i, w i ∈ E.elts ∧ R (v i) (w i)) ∧ ∀ i j, K.r (w i) (w j)

theorem labelRow_closed (cl : Compatible (algebra Q) (algebra X) R) (E : Subalg X) :
    IsSubuniverse (algebra ((labelPower Q Q).prod (labelPower X Q)))
      {p | LabelRow R K E p.1 p.2} :=
  fun s _ h => ⟨fun i => ⟨E.closed s _ (fun j => ((h j).1 i).1),cl s _ _ (fun j => ((h j).1 i).2)⟩,
    fun i k => K.compat s _ _ (fun j => (h j).2 i k)⟩

theorem ClassLift.local_pin (free : BACFree Q) (cl : Compatible (algebra Q) (algebra X) R)
    {E : Subalg X} {U : Set X} (prev : ClassLift R K E.elts)
    (kind : BinaryAbsorbs (algebra E.alg) (Subtype.val ⁻¹' U) ∨ Central (algebra E.alg) (Subtype.val ⁻¹' U))
    (hit : ∃ q x, x ∈ E.elts ∧ R q x ∧ x ∈ U) : ClassLift R K (E.elts ∩ U) := by
  let P := labelPower Q Q
  let W := (P.prod (labelPower X Q)).sub _ (labelRow_closed (K := K) cl E)
  let f (p : W) : P := p.val.1
  let g (i : Q) (p : W) : E.alg := ⟨p.val.2 i,(p.property.1 i).1⟩
  obtain ⟨w,h,same⟩ := prev
  have onto (v : P) : ∃ p, f p = v := ⟨⟨(v,w ∘ v),fun i => h (v i),fun i j => same (v i) (v j)⟩,rfl⟩
  have point : ∃ p : W, ∀ i, (g i p).val ∈ U := by
    obtain ⟨q,x,he,rel,hu⟩ := hit
    exact ⟨⟨(fun _ => q,fun _ => x),fun _ => ⟨he,rel⟩,fun _ _ => K.refl x⟩,fun _ => hu⟩
  have hom : W.Hom P f := fun _ _ => rfl
  have coords (i : Q) : W.Hom E.alg (g i) := fun _ _ => rfl
  obtain ⟨p,inside,eqn⟩ := free_box_onto hom onto coords (free_label_power free Q) kind point id
  exact ⟨p.val.2,fun i => ⟨⟨(p.property.1 i).1,inside i⟩,
    (congrArg (fun q => R q (p.val.2 i)) (show p.val.1 i = i from congrFun eqn i)).mp (p.property.1 i).2⟩,p.property.2⟩

/-- The supported classes in a parent are a singleton or cover the parent quotient. -/
def ClassAlternative (σ : Congruence (algebra X)) (S : Set X) (E : Subalg X) :=
  (∀ x ∈ S ∩ E.elts, ∀ y ∈ S ∩ E.elts, σ.r x y) ∨
    ∀ y ∈ E.elts, ∃ x ∈ S ∩ E.elts, σ.r x y

def support (R : Q → X → Prop) : Set X := {x | ∃ q, R q x}

/-- Transfer a common class through a dividing step. Reindexing one lift of the
identity tuple supplies the complete column of the auxiliary power relation. -/
theorem ClassLift.factor_pin (free : BACFree Q) (cl : Compatible (algebra Q) (algebra X) R)
    {C E : Subalg X} {T σ} (edge : StepAt (.factor T) σ C E)
    (under : ∀ x y, K.r x y → σ.r x y) (prev : ClassLift R K E.elts)
    (alt : ClassAlternative σ (support R) E) (hit : (support R ∩ C.elts).Nonempty) :
    ClassLift R K C.elts := by
  obtain ⟨_,F,ker,_,_,ff,q,cls⟩ := edge
  obtain ⟨a,⟨qa,ra⟩,ha⟩ := hit
  obtain ⟨ea,fa⟩ := (Set.ext_iff.mp cls a).mp ha
  obtain ⟨w,hw,same⟩ := prev
  rcases alt with one | onto
  · refine ⟨w,fun i => ⟨(Set.ext_iff.mp cls _).mpr ⟨(hw i).1,?_⟩,(hw i).2⟩,same⟩
    exact ((ker _ _).mp (one _ ⟨⟨i,(hw i).2⟩,(hw i).1⟩ _ ⟨⟨qa,ra⟩,ea⟩)).trans fa
  let H := (E.image F.hom).alg
  let P := labelPower Q Q
  let J (v : P) (d : H) := ∃ z, LabelRow R K E v z ∧ ∀ i, F.map (z i) = d.val
  let i₀ : Q := Classical.choice inferInstance
  let d₀ : H := ⟨F.map (w i₀),w i₀,(hw i₀).1,rfl⟩
  have col (v : P) : J v d₀ := ⟨w ∘ v,⟨fun i => hw (v i),fun i j => same (v i) (v j)⟩,
    fun i => (ker _ _).mp (under _ _ (same (v i) i₀))⟩
  have sd : Subdirect J := by
    refine ⟨fun v => ⟨d₀,col v⟩,?_⟩
    rintro ⟨_,y,ey,rfl⟩
    obtain ⟨x,⟨⟨l,rx⟩,ex⟩,eqn⟩ := onto y ey
    exact ⟨fun _ => l,fun _ => x,⟨fun _ => ⟨ex,rx⟩,fun _ _ => K.refl x⟩,fun _ => (ker _ _).mp eqn⟩
  have comp : Compatible (algebra P) (algebra H) J := by
    intro s v d h; choose z hz hd using h
    refine ⟨fun i => X.op (fun j => z j i),⟨fun i => ⟨E.closed s _ (fun j => ((hz j).1 i).1),
      cl s _ _ (fun j => ((hz j).1 i).2)⟩,fun i k => K.compat s _ _ (fun j => (hz j).2 i k)⟩,?_⟩
    exact fun i => (F.hom s _).trans (congrArg F.target.op (funext (fun j => hd j i)))
  have all := full_of_column (free_label_power free Q).1 ff comp sd ⟨d₀,col⟩
  obtain ⟨z,h,atq⟩ := all id ⟨q,a,ea,fa⟩
  exact ⟨z,fun i => ⟨(Set.ext_iff.mp cls _).mpr ⟨(h.1 i).1,atq i⟩,(h.1 i).2⟩,h.2⟩

end ZhukCSP.Simplified

