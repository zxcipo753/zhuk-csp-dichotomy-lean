import ZhukCSP.RectangularIncidences

namespace ZhukCSP

def StrictCongruenceAbove {M : Alg S A} (R : A → A → Prop) (σ : Congruence M) :=
  (∀ a b, R a b → σ.r a b) ∧ ∃ a b, σ.r a b ∧ ¬ R a b

def LeastCongruenceAbove {M : Alg S A} (R : A → A → Prop) (σ : Congruence M) :=
  StrictCongruenceAbove R σ ∧ ∀ τ : Congruence M, StrictCongruenceAbove R τ → ConLe σ τ

/-- The intersection of all congruences strictly above an incidence. -/
def congruenceSuccessor {M : Alg S A} (θ : Congruence M) : Congruence M where
  r a b := ∀ τ : Congruence M, StrictCongruenceAbove θ.r τ → τ.r a b
  iseqv := {
    refl := fun _ τ _ => τ.refl _
    symm := fun h τ up => τ.symm (h τ up)
    trans := fun h k τ up => τ.trans (h τ up) (k τ up) }
  compat := fun s x y h τ up => τ.compat s x y (fun i => h i τ up)

theorem congruenceSuccessor_least {M : Alg S A} {θ : Congruence M} (irr : IrreducibleCongruence θ) :
    LeastCongruenceAbove θ.r (congruenceSuccessor θ) := by
  obtain ⟨a,b,h,miss⟩ := irr
  refine ⟨⟨fun x y he τ up => up.1 x y he,a,b,fun τ up => ?_,miss⟩,fun τ up _ _ e => e τ up⟩
  exact h τ.r ⟨τ.compat,fun e f g => τ.trans (τ.symm (up.1 _ _ e)) (τ.trans g (up.1 _ _ f)),up.1,up.2⟩

/-- Transport a supercongruence through a subdirect binary subalgebra.
Representatives at a common right endpoint are equivalent on the left. -/
def transportCongruence {M : Alg S A} {N : Alg S B} {R : A → B → Prop} (cl : Compatible M N R)
    (right : ∀ b, ∃ a, R a b) (σ : Congruence M) (contains : ∀ a a', Shared R a a' → σ.r a a') :
    Congruence N where
  r b b' := ∃ a a', R a b ∧ R a' b' ∧ σ.r a a'
  iseqv := {
    refl := fun b => by obtain ⟨a,h⟩ := right b; exact ⟨a,a,h,h,σ.refl _⟩
    symm := fun ⟨a,a',h,k,e⟩ => ⟨a',a,k,h,σ.symm e⟩
    trans := fun ⟨a,a',h,k,e⟩ ⟨c,c',l,n,f⟩ => ⟨a,c',h,n,σ.trans e (σ.trans (contains _ _ ⟨_,k,l⟩) f)⟩ }
  compat := by
    intro s x y h
    choose a b ha hb eqn using h
    exact ⟨M.op s a,M.op s b,cl s a x ha,cl s b y hb,σ.compat s a b eqn⟩

theorem transport_on_rows {M : Alg S A} {N : Alg S B} {R : A → B → Prop} (cl : Compatible M N R)
    (right : ∀ b, ∃ a, R a b) (σ : Congruence M) (sub : ∀ a a', Shared R a a' → σ.r a a')
    {a a' b b'} (h : R a b) (k : R a' b') :
    (transportCongruence cl right σ sub).r b b' ↔ σ.r a a' :=
  ⟨fun ⟨_,_,hx,hy,e⟩ => σ.trans (sub _ _ ⟨_,h,hx⟩) (σ.trans e (sub _ _ ⟨_,hy,k⟩)),
    fun e => ⟨a,a',h,k,e⟩⟩

theorem transport_strict {M : Alg S A} {N : Alg S B} {R : A → B → Prop} (cl : Compatible M N R)
    (sd : Subdirect R) (rect : RectangularAt R) (σ : Congruence M) (up : StrictCongruenceAbove (Shared R) σ) :
    StrictCongruenceAbove (Shared (fun b a => R a b)) (transportCongruence cl sd.2 σ up.1) := by
  obtain ⟨a,a',e,miss⟩ := up.2
  obtain ⟨b,h⟩ := sd.1 a
  obtain ⟨b',k⟩ := sd.1 a'
  exact ⟨fun _ _ ⟨c,hc,kc⟩ => ⟨c,c,hc,kc,σ.refl _⟩,b,b',⟨a,a',h,k,e⟩,
    fun ⟨c,hc,kc⟩ => miss ⟨b',rect h hc kc,k⟩⟩

/-- In a subdirect rectangular binary relation the two least strict
supercongruences define the same equality on quotient labels of rows. -/
theorem least_congruence_correspondence {M : Alg S A} {N : Alg S B} {R : A → B → Prop}
    (cl : Compatible M N R) (sd : Subdirect R) (rect : RectangularAt R) {σ : Congruence M} {τ : Congruence N}
    (ls : LeastCongruenceAbove (Shared R) σ) (lt : LeastCongruenceAbove (Shared (fun b a => R a b)) τ)
    {a a' b b'} (h : R a b) (k : R a' b') : σ.r a a' ↔ τ.r b b' := by
  let R' := fun b a => R a b
  have cl' : Compatible N M R' := fun s x y hh => cl s y x hh
  have sd' : Subdirect R' := ⟨sd.2,sd.1⟩
  have rect' : RectangularAt R' := fun h k l => rect l k h
  exact ⟨fun e => (transport_on_rows cl' sd.1 τ lt.1.1 h k).mp
      (ls.2 _ (transport_strict cl' sd' rect' τ lt.1) _ _ e),
    fun e => (transport_on_rows cl sd.2 σ ls.1.1 h k).mp
      (lt.2 _ (transport_strict cl sd rect σ ls.1) _ _ e)⟩

end ZhukCSP
