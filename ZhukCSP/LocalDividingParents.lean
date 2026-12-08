import ZhukCSP.SimultaneousTraces

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} {B C D P : Subalg X}

/-- Histories with arbitrary BA, C and S steps. An S step may strictly
contain its simultaneous witness. -/
inductive LocalHistory {X : StrategyCarrier m} : Subalg X → Subalg X → Prop
  | refl (U) : LocalHistory U U
  | cons {U V W T} (edge : Step (.localStep T) U V) (old : LocalHistory V W) : LocalHistory U W

theorem LocalHistory.strong (h : LocalHistory C B) : Strong C B := by
  induction h with
  | refl => exact .refl _
  | cons e _ ih => exact .cons e ih

/-- Pick an absorbing part of a local step containing an entire S-free
descendant. Lemma 64 allows arbitrary intervening global factors. -/
theorem local_absorbing_part {T} (edge : Step (.localStep T) D P) (later : Strong C D)
    (free : SFree C.alg) :
    ∃ K : Set X, C.elts ⊆ K ∧ K ⊆ D.elts ∧ Absorbing (algebra X) K P.elts := by
  have path := later.trans (.cons edge (.refl _))
  obtain ⟨_,sub,_,typed⟩ := edge
  cases T with
  | ba => exact ⟨_,later.subset,Set.Subset.rfl,ambient_absorption sub.subset ⟨2,typed⟩⟩
  | central => exact ⟨_,later.subset,Set.Subset.rfl,ambient_absorption sub.subset typed.absorbs⟩
  | strong =>
    obtain ⟨W,inc,ne,ba,cen⟩ := typed
    have hom : P.alg.Hom X Subtype.val := fun _ _ => rfl
    let K : Subalg X := ⟨Subtype.val '' W,ne.image _,image_closed hom ba.2.2.1⟩
    have pre : (Subtype.val ⁻¹' K.elts : Set P.alg) = W := Set.preimage_image_eq W Subtype.val_injective
    have both : BothIn K.elts P := ⟨pre ▸ ba,pre ▸ cen⟩
    have incl : K.elts ⊆ D.elts := fun _ ⟨x,hx,e⟩ => e ▸ inc hx
    obtain ⟨x,hx⟩ := ne
    exact ⟨K.elts,sfree_inside_both path free both ⟨x.val,x.property,x,hx,rfl⟩,incl,
      ambient_absorption (incl.trans sub.subset) ⟨2,both.1⟩⟩

theorem absorbing_trace_inside {M : Alg S A} {K U V : Set A} (h : Absorbing M K V)
    (sub : U ⊆ V) (cl : IsSubuniverse M U) : Absorbing M (U ∩ K) U := by
  obtain ⟨k,pos,_,kc,_,t,ht⟩ := h
  exact ⟨k,pos,Set.inter_subset_left,fun s x hx => ⟨cl s _ (fun j => (hx j).1),kc s _ (fun j => (hx j).2)⟩,
    cl,t,fun x j inside good => ⟨term_closed cl t x inside,ht x j (fun l => sub (inside l)) (fun l n => (good l n).2)⟩⟩

theorem local_absorbing_envelope (hist : LocalHistory D B) (later : Strong C D) (free : SFree C.alg) :
    ∃ U : Set X, C.elts ⊆ U ∧ U ⊆ D.elts ∧ Absorbing (algebra X) U B.elts := by
  induction hist with
  | refl U =>
    exact ⟨U.elts,later.subset,Set.Subset.rfl,1,by decide,Set.Subset.rfl,U.closed,U.closed,.var 0,
      fun x _ h _ => h 0⟩
  | cons e _ ih =>
    obtain ⟨U,target,sub,abs⟩ := ih (later.trans (.cons e (.refl _)))
    obtain ⟨K,includeC,inside,ab⟩ := local_absorbing_part e later free
    have cl := (Classical.choose_spec abs).2.2.1
    exact ⟨U ∩ K,fun x hx => ⟨target hx,includeC hx⟩,fun _ h => inside h.2,
      absorbing_trans (absorbing_trace_inside ab sub cl) abs⟩

theorem LocalHistory.absorbs_of_sfree (hist : LocalHistory B P) (free : SFree B.alg) :
    Absorbing (algebra X) B.elts P.elts := by
  obtain ⟨U,l,r,h⟩ := local_absorbing_envelope hist (.refl _) free
  exact Set.Subset.antisymm r l ▸ h

/-- Lemma 13 for the whole local part of the strong order, including S. -/
theorem next_after_local_steps [Nonempty X] (B : Subalg X) [Nontrivial B.alg]
    (hist : LocalHistory B (Subalg.full X)) : NextBlock B := by
  by_cases free : BACFree B.alg
  · exact next_at_absorbing_parent B (hist.absorbs_of_sfree free.sFree)
  · exact next_of_not_free B free

end ZhukCSP.Simplified
