import ZhukCSP.Absorption

namespace ZhukCSP

/-- Closure under filling the fourth corner, with all other coordinates
grouped into the second argument. -/
def RectangularAt (R : A → B → Prop) :=
  ∀ {a b x y}, R a x → R b x → R b y → R a y

def rectangularCongruence {M : Alg S A} {N : Alg S B} {R : A → B → Prop}
    (cl : Compatible M N R) (onto : ∀ a, ∃ b, R a b) (rect : RectangularAt R) :
    Congruence M where
  r := Shared R
  iseqv := {
    refl a := by obtain ⟨b,h⟩ := onto a; exact ⟨b,h,h⟩
    symm := fun ⟨b,h,g⟩ => ⟨b,g,h⟩
    trans := fun ⟨x,h,g⟩ ⟨y,q,r⟩ => ⟨y,rect h g q,r⟩ }
  compat := by
    intro s x y h; choose z hx hy using h
    exact ⟨N.op s z,cl s x z hx,cl s y z hy⟩

def StableUnder {M : Alg S A} (θ : Congruence M) (Q : A → A → Prop) :=
  ∀ {a a' b b'}, θ.r a a' → θ.r b b' → Q a b → Q a' b'

/-- The competing binary relations are compatible and saturated under the
congruence. They need not be equivalence relations. -/
structure StrictExtension {M : Alg S A} (θ : Congruence M) (Q : A → A → Prop) : Prop where
  closed : Compatible M M Q
  stable : StableUnder θ Q
  contains : ∀ a b, θ.r a b → Q a b
  strict : ∃ a b, Q a b ∧ ¬ θ.r a b

def congruenceStar {M : Alg S A} (θ : Congruence M) (a b : A) :=
  ∀ Q, StrictExtension θ Q → Q a b

def IrreducibleCongruence {M : Alg S A} (θ : Congruence M) :=
  ∃ a b, congruenceStar θ a b ∧ ¬ θ.r a b

theorem star_strict {M : Alg S A} {θ : Congruence M} (irr : IrreducibleCongruence θ) :
    StrictExtension θ (congruenceStar θ) where
  closed s x y h Q hQ := hQ.closed s x y (fun i => h i Q hQ)
  stable ha hb h Q hQ := hQ.stable ha hb (h Q hQ)
  contains a b hab _Q hQ := hQ.contains a b hab
  strict := irr

/-- A tuple outside the constraint belongs to every strictly weaker compatible
constraint on this scope. This is the intersection clause of criticality. -/
def CriticalTuple (M : Alg S A) (N : Alg S B) (R : A → B → Prop) :=
  ∃ a b, ¬ R a b ∧ ∀ Q : A → B → Prop, Compatible M N Q → (∀ x y, R x y → Q x y) →
    (∃ x y, Q x y ∧ ¬ R x y) → Q a b

/-- Zhuk 8.11. The distinguished coordinate occurs essentially, expressed by
two rows with distinct fibers. The remaining coordinates may have a proper
joint projection. -/
theorem critical_rectangular_irreducible {M : Alg S A} {N : Alg S B} {R : A → B → Prop}
    (cl : Compatible M N R) (onto : ∀ a, ∃ b, R a b) (rect : RectangularAt R)
    (essential : ∃ a b, ¬ Shared R a b) (crit : CriticalTuple M N R) :
    IrreducibleCongruence (rectangularCongruence cl onto rect) := by
  let θ := rectangularCongruence cl onto rect
  let expand (Q : A → A → Prop) (a : A) (t : B) := ∃ b, Q a b ∧ R b t
  obtain ⟨x,t,miss,key⟩ := crit
  have weaken (Q : A → A → Prop) (hQ : StrictExtension θ Q) : expand Q x t := by
    apply key (expand Q)
    · intro s a v h; choose b hab hb using h
      exact ⟨M.op s b,hQ.closed s a b hab,cl s b v hb⟩
    · exact fun a b h => ⟨a,hQ.contains a a (θ.refl a),h⟩
    · obtain ⟨a,b,h,n⟩ := hQ.strict
      obtain ⟨v,hv⟩ := onto b
      exact ⟨a,v,⟨b,h,hv⟩,fun ha => n ⟨v,ha,hv⟩⟩
  have top : StrictExtension θ (fun _ _ => True) := {
    closed := fun _ _ _ _ => trivial, stable := fun _ _ _ => trivial,
    contains := fun _ _ _ => trivial,
    strict := by obtain ⟨a,b,h⟩ := essential; exact ⟨a,b,trivial,h⟩ }
  obtain ⟨b,_,hb⟩ := weaken _ top
  refine ⟨x,b,fun Q hQ => ?_,?_⟩
  · obtain ⟨d,hd,hr⟩ := weaken Q hQ
    exact hQ.stable (θ.refl x) (show θ.r d b from ⟨t,hr,hb⟩) hd
  · rintro ⟨y,hx,hy⟩; exact miss (rect hx hy hb)

/-- Permitting the least strict stable extension genuinely weakens the
constraint and preserves compatibility. -/
theorem rectangular_star_weakening {M : Alg S A} {N : Alg S B} {R : A → B → Prop}
    (cl : Compatible M N R) (onto : ∀ a, ∃ b, R a b) (rect : RectangularAt R)
    (irr : IrreducibleCongruence (rectangularCongruence cl onto rect)) :
    let θ := rectangularCongruence cl onto rect
    let Q a t := ∃ b, congruenceStar θ a b ∧ R b t
    Compatible M N Q ∧ (∀ a t, R a t → Q a t) ∧ ∃ a t, Q a t ∧ ¬ R a t := by
  let θ := rectangularCongruence cl onto rect
  have extn := star_strict irr
  refine ⟨?_,fun a t h => ⟨a,extn.contains a a (θ.refl a),h⟩,?_⟩
  · intro s x y h; choose b hb hr using h
    exact ⟨M.op s b,extn.closed s x b hb,cl s b y hr⟩
  · obtain ⟨a,b,h,n⟩ := irr; obtain ⟨t,ht⟩ := onto b
    exact ⟨a,t,⟨b,h,ht⟩,fun ht' => n ⟨t,ht',ht⟩⟩

end ZhukCSP
