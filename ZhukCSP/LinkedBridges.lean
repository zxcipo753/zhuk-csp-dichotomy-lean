import ZhukCSP.Bridges
import ZhukCSP.Coverings

namespace ZhukCSP

abbrev DomainAt (D : Domains V A) (v : V) := {a : A // (v,a) ∈ D}

/-- The identity bridge for a proper congruence compares the two pairs
coordinate by coordinate modulo that congruence. -/
def Bridge.identity {M : Alg S A} (θ : Congruence M) (pr : ∃ a b, ¬ θ.r a b) : Bridge θ θ where
  rel := PairRelated θ
  closed s x y h := ⟨θ.compat s _ _ (fun i => (h i).1),θ.compat s _ _ (fun i => (h i).2)⟩
  stableL := fun h g => ⟨θ.trans (θ.symm h.1) g.1,θ.trans (θ.symm h.2) g.2⟩
  stableR := fun h g => ⟨θ.trans g.1 h.1,θ.trans g.2 h.2⟩
  left_dom a b _ := ⟨(a,b),θ.refl a,θ.refl b⟩
  right_dom a b _ := ⟨(a,b),θ.refl a,θ.refl b⟩
  strictL := by obtain ⟨a,b,n⟩ := pr; exact ⟨(a,b),(a,b),⟨θ.refl a,θ.refl b⟩,n⟩
  strictR := by obtain ⟨a,b,n⟩ := pr; exact ⟨(a,b),(a,b),⟨θ.refl a,θ.refl b⟩,n⟩
  detects := fun h => ⟨fun e => θ.trans (θ.symm h.1) (θ.trans e h.2),
    fun e => θ.trans h.1 (θ.trans e (θ.symm h.2))⟩

/-- Concatenating reflexive bridges preserves every pair already covered.
Finitely many pair witnesses therefore supply one full-diagonal self-bridge. -/
theorem full_diagonal_of_pair_bridges [Fintype A] {M : Alg S A} {θ : Congruence M}
    (irr : IrreducibleCongruence θ) (each : ∀ a b, ∃ F : Bridge θ θ,
      (∀ c, F.rel (c,c) (c,c)) ∧ F.rel (a,a) (b,b)) :
    ∃ F : Bridge θ θ, ∀ a b, F.rel (a,a) (b,b) := by
  classical
  have all (U : Finset (A × A)) : ∃ F : Bridge θ θ, (∀ c, F.rel (c,c) (c,c)) ∧
      ∀ x ∈ U, F.rel (x.1,x.1) (x.2,x.2) := by
    induction U using Finset.induction_on with
    | empty =>
      obtain ⟨a,b,_,n⟩ := irr
      exact ⟨Bridge.identity θ ⟨a,b,n⟩,fun c => ⟨θ.refl c,θ.refl c⟩,by simp⟩
    | insert x U _ ih =>
      obtain ⟨F,refl,old⟩ := ih; obtain ⟨G,rg,new⟩ := each x.1 x.2
      refine ⟨F.comp G irr,fun c => (F.comp_diagonal G irr c c).mpr ⟨c,refl c,rg c⟩,?_⟩
      intro y hy; apply (F.comp_diagonal G irr _ _).mpr
      rcases Finset.mem_insert.mp hy with rfl | h
      · exact ⟨y.1,refl _,new⟩
      · exact ⟨y.2,old y h,rg _⟩
  obtain ⟨F,_,h⟩ := all Finset.univ
  exact ⟨F,fun a b => h (a,b) (Finset.mem_univ _)⟩

variable {net : J → Table V A} {D : Domains V A} {M : ∀ v, Alg S (DomainAt D v)}

/-- A bridge contains all value pairs connected by this particular walk. -/
def Tracks {u v : V} {θ : Congruence (M u)} {φ : Congruence (M v)}
    (F : Bridge θ φ) (p : Walk net u v) := ∀ (a : DomainAt D u) (b : DomainAt D v),
    p.Connects D a.val b.val → F.rel (a,a) (b,b)

theorem tracks_append {u v z : V} {θ : Congruence (M u)} {φ : Congruence (M v)}
    {ψ : Congruence (M z)} {F : Bridge θ φ} {G : Bridge φ ψ} {p : Walk net u v} {q : Walk net v z}
    (irr : IrreducibleCongruence φ) (hp : Tracks F p) (hq : Tracks G q) :
    Tracks (F.comp G irr) (p.append q) := by
  intro a b h; obtain ⟨c,ha,hb⟩ := (Walk.connects_append ..).mp h
  let t : DomainAt D v := ⟨c,Walk.end_mem ha⟩
  exact (F.comp_diagonal G irr _ _).mpr ⟨t,hp a t ha,hq t b hb⟩

/-- The bridge data for each pair of columns includes the projection of the
original rows. All vertex algebras use their actual domains. -/
def HasRowBridges (net : J → Table V A) (D : Domains V A) {M : ∀ v, Alg S (DomainAt D v)}
    (θ : ∀ v, Congruence (M v)) := ∀ r i j,
  ∃ F : Bridge (θ ((net r).scope i)) (θ ((net r).scope j)), ∀ t (h : (net r).Valid D t),
    F.rel (⟨t i,h.2.1 i⟩,⟨t i,h.2.1 i⟩) (⟨t j,h.2.1 j⟩,⟨t j,h.2.1 j⟩)

theorem bridge_tracks_walk {θ : ∀ v, Congruence (M v)} (irr : ∀ v, IrreducibleCongruence (θ v))
    (rows : HasRowBridges net D θ) {u v} (p : Walk net u v) :
    ∃ F : Bridge (θ u) (θ v), Tracks F p := by
  induction p with
  | nil =>
    obtain ⟨a,b,_,n⟩ := irr u
    refine ⟨Bridge.identity _ ⟨a,b,n⟩,fun x y h => ?_⟩
    have eqn : x = y := Subtype.ext h.1
    subst y; exact ⟨(θ u).refl x,(θ u).refl x⟩
  | step r i j p ih =>
    obtain ⟨F,hF⟩ := ih; obtain ⟨G,hG⟩ := rows r i j
    refine ⟨F.comp G (irr _),?_⟩
    rintro a b ⟨t,ht,hp,he⟩
    let c : DomainAt D ((net r).scope i) := ⟨t i,ht.2.1 i⟩
    have eqn : (⟨t j,ht.2.1 j⟩ : DomainAt D ((net r).scope j)) = b := Subtype.ext he
    exact (F.comp_diagonal G (irr _) _ _).mpr ⟨c,hF a c hp,eqn ▸ hG t ht⟩

/-- The full-diagonal conclusion used from 8.22.1. A connected system of
incidence bridges can be anchored at each variable via cycle consistency. -/
theorem full_bridge_of_linked [Fintype A] {θ : ∀ v, Congruence (M v)}
    (irr : ∀ v, IrreducibleCongruence (θ v)) (rows : HasRowBridges net D θ)
    (cc : CycleConsistent net D) (linked : InstanceLinked net D) {v : V} (occ : Occurs net v) :
    ∃ F : Bridge (θ v) (θ v), ∀ a b, F.rel (a,a) (b,b) := by
  classical
  let _ := Fintype.ofFinite (DomainAt D v)
  apply full_diagonal_of_pair_bridges (irr v)
  intro a b; obtain ⟨p,hp⟩ := linked v occ a.val b.val a.property b.property
  obtain ⟨F,hF⟩ := bridge_tracks_walk irr rows p
  exact ⟨F,fun c => hF c c (cc.2 v c.val c.property p),hF a b hp⟩

end ZhukCSP
