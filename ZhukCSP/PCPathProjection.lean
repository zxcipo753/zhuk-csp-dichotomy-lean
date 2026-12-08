import ZhukCSP.PCFormulaRows
import ZhukCSP.NetworkFormulas

namespace ZhukCSP.StrategyStage.PathFormula

variable {V A : Type} [Fintype A] {S : StrategyStage V A m} {E : Domains V A} {u v : V}

/-- The two output coordinates form a single product algebra. Its
projected PC block is rectangular, and each marginal is minimal. -/
theorem pc_full (P : PathFormula S u v) (red : MinimalDomainStep S E) (kind : red.kind = .pc)
    (block : P.BoxPC E) (full : ∀ a b, (u,a) ∈ S.domains → (v,b) ∈ S.domains → P.Connects S.domains a b)
    {s₀ t₀} (seed : P.Connects E s₀ t₀) {a b} (ha : (u,a) ∈ E) (hb : (v,b) ∈ E) : P.Connects E a b := by
  classical
  obtain ⟨s,hs,_,_⟩ := seed
  have hit : (P.box E).Nonempty := ⟨P.witness red.subset hs,hs.2⟩
  let l := P.coord P.start P.start_label
  let r := P.coord P.finish P.finish_label
  let g (x : P.witnesses) := (l x,r x)
  have onto : Function.Surjective g := by
    rintro ⟨x,y⟩; obtain ⟨z,hz,ex,ey⟩ := full _ _ x.property y.property
    exact ⟨P.witness (fun _ h => h) hz,Prod.ext (Subtype.ext ex) (Subtype.ext ey)⟩
  have hom : AlgHom (singleAlg P.witnesses.op) (singleAlg (prodOp (S.op u) (S.op v))) g :=
    fun k x => Prod.ext (P.coord_hom' _ P.start_label k x) (P.coord_hom' _ P.finish_label k x)
  have cf := red.centerFree kind
  have bf := red.binaryFree (.inr kind)
  have box := pc_image_block P.witnesses.special (special_wnu_prod (S.special u) (S.special v))
    (centerFree_prod (S.special u) (S.special v) (cf u) (cf v))
    (binaryFree_prod (S.special u).1.2.1 (S.special v).1.2.1 (bf u) (bf v)) hom onto block hit
  have ol : Function.Surjective l := fun x => by
    obtain ⟨y,e⟩ := onto (x,⟨b,red.subset hb⟩); exact ⟨y,congrArg Prod.fst e⟩
  have or' : Function.Surjective r := fun y => by
    obtain ⟨x,e⟩ := onto (⟨a,red.subset ha⟩,y); exact ⟨x,congrArg Prod.snd e⟩
  obtain ⟨x,hx,ex⟩ := P.reduced_coord red kind block _ P.start_label ol hit ha
  obtain ⟨y,hy,ey⟩ := P.reduced_coord red kind block _ P.finish_label or' hit hb
  have splice := pc_product_splice (S.special u) (S.special v) (cf u) (cf v) box
    (show (l x,r x) ∈ g '' P.box E from ⟨x,hx,rfl⟩) (show (l y,r y) ∈ g '' P.box E from ⟨y,hy,rfl⟩)
  obtain ⟨z,hz,e⟩ := splice
  exact ⟨P.values z,⟨z.property,hz⟩,(congrArg (fun t => t.1.val) e).trans ex,
    (congrArg (fun t => t.2.val) e).trans ey⟩

/-- Identify the endpoints of the open path. Full coverage of the old
diagonal is the precise condition needed for the PC trace. -/
theorem pc_diagonal (P : PathFormula S u u) (red : MinimalDomainStep S E) (kind : red.kind = .pc)
    (block : P.BoxPC E) (full : ∀ a, (u,a) ∈ S.domains → P.Connects S.domains a a)
    {s₀} (seed : P.Connects E s₀ s₀) {a} (ha : (u,a) ∈ E) : P.Connects E a a := by
  classical
  let F := P.equalEnds
  let l := P.coord P.start P.start_label
  let r := P.coord P.finish P.finish_label
  let f (x : F.witnesses) : P.witnesses := ⟨x.val,x.property.1⟩
  have onto (b : DomainAt S.domains u) : ∃ x : P.witnesses, l x = b ∧ r x = b := by
    obtain ⟨x,h,e,g⟩ := full _ b.property
    exact ⟨P.witness (fun _ h => h) h,Subtype.ext e,Subtype.ext g⟩
  obtain ⟨z,hz,ez⟩ := (P.equalEnds_output E s₀).mpr seed
  let : Nonempty F.witnesses := ⟨F.witness red.subset hz⟩
  have cut : F.BoxPC E := pc_trace_after_joins (I := Unit) P.witnesses.special
    (fun _ => (S.special u).1.2.1) (f := f) (w := F.witnesses.op) (fun _ _ => rfl)
    (l := fun _ => l) (r := fun _ => r) (fun _ => P.coord_hom' _ P.start_label) (fun _ => P.coord_hom' _ P.finish_label)
    (fun _ b => by obtain ⟨x,h,k⟩ := onto b; exact ⟨x,fun _ => h.trans k.symm,h⟩)
    (fun x h => ⟨⟨x.val,x.property,congrArg Subtype.val (h ())⟩,rfl⟩) block
  have sur : Function.Surjective (F.coord P.start P.start_label) := by
    intro b; obtain ⟨x,h,g⟩ := onto b
    exact ⟨⟨x.val,x.property,congrArg Subtype.val (h.trans g.symm)⟩,h⟩
  obtain ⟨x,hx,e⟩ := F.reduced_coord red kind cut P.start P.start_label sur
    ⟨F.witness red.subset hz,hz.2⟩ ha
  exact ⟨F.values x,⟨x.property.1,hx⟩,e,x.property.2.symm.trans e⟩

end ZhukCSP.StrategyStage.PathFormula
