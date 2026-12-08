import ZhukCSP.FourTypes
import ZhukCSP.BridgeSupport
import ZhukCSP.GeometricCenters

namespace ZhukCSP

inductive CutKind where | binary | central | pc | affine
  deriving DecidableEq, Repr

structure DomainCut (A : Type) where
  kind : CutKind
  keep : Finset A

/-- The PC and affine choices record an actual fibre of a nontrivial quotient. -/
def CutKind.realizes [Finite A] (w : Op A m) (U : Set A) : CutKind → Prop
  | .binary => BinaryAbsorbs (singleAlg w) U
  | .central => Simplified.Central (singleAlg w) U
  | .pc => ∃ (B : Type) (_ : Fintype B) (_ : Nontrivial B) (v : Op B m) (f : A → B) (b : B),
      Function.Surjective f ∧ AlgHom (singleAlg w) (singleAlg v) f ∧
      PolynomiallyComplete (singleAlg v) ∧ U = {a | f a = b}
  | .affine => ∃ (p : Nat) (_ : p.Prime) (f : A → ZMod p) (b : ZMod p), Function.Surjective f ∧
      AlgHom (singleAlg w) (singleAlg (sumOp m)) f ∧ U = {a | f a = b}

theorem proper_fibre {f : A → B} (onto : Function.Surjective f) [Nontrivial B] :
    ∃ b, ({a | f a = b} : Set A).Nonempty ∧ {a | f a = b} ≠ Set.univ := by
  obtain ⟨b,c,ne⟩ := exists_pair_ne B
  obtain ⟨x,hx⟩ := onto b
  obtain ⟨y,hy⟩ := onto c
  exact ⟨b,⟨x,hx⟩,fun e => ne ((show f y = b from Set.eq_univ_iff_forall.mp e y).symm.trans hy)⟩

theorem fourTypes_cut [Fintype A] [Nontrivial A] {w : Op A m} (hw : SpecialWNU w) :
    ∃ (k : CutKind) (U : Set A), k.realizes w U ∧ U.Nonempty ∧ U ≠ Set.univ := by
  rcases fourTypes_finite hw with ⟨U,h,pr,hb⟩ | ⟨U,h,pr,hc⟩ | ⟨B,fb,nb,v,f,onto,hom,pc⟩ | ⟨p,hp,f,onto,hom⟩
  · exact ⟨.binary,U,hb,h,pr⟩
  · exact ⟨.central,U,Simplified.central_of_relational hc,h,pr⟩
  · obtain ⟨b,h,pr⟩ := proper_fibre onto
    exact ⟨.pc,_,⟨B,fb,nb,v,f,b,onto,hom,pc,rfl⟩,h,pr⟩
  · let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨b,h,pr⟩ := proper_fibre onto
    exact ⟨.affine,_,⟨p,hp,f,b,onto,fun _ x => hom x,rfl⟩,h,pr⟩

def DomainCut.Genuine [Finite A] (c : DomainCut A) (w : Op A m) (D : Finset A) :=
  ∃ cl : IsSubuniverse (singleAlg w) (D : Set A),
    c.kind.realizes (subOp cl) {x | x.val ∈ c.keep}

/-- A fixed finite template admits a table of concrete cuts for every closed
nonsingleton domain. Its entries can be supplied as ordinary finite data. -/
theorem exists_dispatch_table [Fintype A] {w : Op A m} (hw : SpecialWNU w) :
    ∃ table : Finset A → Option (DomainCut A), ∀ D : Finset A,
      IsSubuniverse (singleAlg w) (D : Set A) → 1 < D.card →
      ∃ c, table D = some c ∧ c.Genuine w D ∧ c.keep.Nonempty ∧ c.keep ⊂ D := by
  classical
  have entries (D : Finset A) : ∃ choice : Option (DomainCut A),
      IsSubuniverse (singleAlg w) (D : Set A) → 1 < D.card →
      ∃ c, choice = some c ∧ c.Genuine w D ∧ c.keep.Nonempty ∧ c.keep ⊂ D := by
    by_cases ok : IsSubuniverse (singleAlg w) (D : Set A) ∧ 1 < D.card
    case neg => exact ⟨none,fun h g => (ok ⟨h,g⟩).elim⟩
    let cl := ok.1
    have card : 1 < Fintype.card (↥D) := by simpa using ok.2
    let _ : Nontrivial (↥D) := Fintype.one_lt_card_iff_nontrivial.mp card
    obtain ⟨k,U,h,ne,proper⟩ := fourTypes_cut (special_wnu_subOp hw cl)
    let B := D.filter (fun a => ∃ e : a ∈ D, (⟨a,e⟩ : ↥D) ∈ U)
    have mem (x : ↥D) : x.val ∈ B ↔ x ∈ U :=
      ⟨fun hx => by obtain ⟨_,_,he⟩ := Finset.mem_filter.mp hx; exact he,
       fun hx => Finset.mem_filter.mpr ⟨x.property,x.property,hx⟩⟩
    let c : DomainCut A := ⟨k,B⟩
    have e : {x : ↥D | x.val ∈ B} = U := Set.ext mem
    obtain ⟨a,ha⟩ := ne
    exact ⟨some c,fun _ _ => ⟨c,rfl,⟨cl,e.symm ▸ h⟩,⟨a.val,(mem a).mpr ha⟩,
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,fun eqn =>
        proper (Set.eq_univ_iff_forall.mpr (fun x => (mem x).mp ((show D ⊆ B from eqn.ge) x.property)))⟩⟩⟩
  choose table ht using entries; exact ⟨table,ht⟩

end ZhukCSP
