import ZhukCSP.StrategyPullbacks

namespace ZhukCSP.StrategyCarrier

/-- A tower of typed embeddings, in outermost to innermost order. The
index is the total number of steps and the map embeds its last carrier. -/
inductive Tower : {X Y : StrategyCarrier m} → (X → Y) → Nat → Prop
  | nil (X : StrategyCarrier m) : Tower (id : X → X) 0
  | cons {X Y Z : StrategyCarrier m} {i : Y → X} {j : Z → Y} {K : StrategyKind (m+2)}
      (hom : Hom Y X i) (inj : Function.Injective i) (typed : Block K X (Set.range i))
      (tail : Tower j n) : Tower (i ∘ j) (n+1)

variable {A B C X : StrategyCarrier m}

theorem Tower.good {f : A → B} (t : Tower f n) : Admissible f := by
  induction t with
  | nil => exact admissible_id _
  | cons hom _ typed _ ih => exact .comp (.block hom typed) ih

theorem Tower.injective {f : A → B} (t : Tower f n) : Function.Injective f := by
  induction t with
  | nil => exact Function.injective_id
  | cons _ inj _ _ ih => exact inj.comp ih

theorem Tower.append {f : A → B} (p : Tower f n) {g : C → A} (q : Tower g k) :
    Tower (f ∘ g) (k+n) := by
  induction p with
  | nil => exact q
  | @cons _ _ _ _ i j _ hom inj typed _ ih => exact .cons (i := i) (j := j ∘ g) hom inj typed (ih q)

/-- Pull a tower back without changing its length. Both endpoint maps and
the exact lifting property are retained for use at the next induction. -/
theorem Tower.pull {f : X → B} (hf : Admissible f) {i : A → B} (t : Tower i n)
    (hit : ∃ x a, f x = i a) :
    ∃ (P : StrategyCarrier m) (j : P → X) (g : P → A), Tower j n ∧ Admissible g ∧
      (∀ z, f (j z) = i (g z)) ∧ ∀ x a, f x = i a → ∃ z, j z = x ∧ g z = a := by
  induction t generalizing X with
  | nil B =>
    exact ⟨X,id,f,.nil _,hf,fun _ => rfl,fun x _ e => ⟨x,rfl,e⟩⟩
  | @cons n B Y A i k K hom inj typed tail ih =>
    obtain ⟨x,a,e⟩ := hit
    obtain ⟨Q,j,g,hj,ij,pj,hg,comm,lift⟩ := pullback_step hf hom inj typed ⟨x,k a,e⟩
    obtain ⟨y,ey,gy⟩ := lift x (k a) e
    obtain ⟨P,l,u,tl,hu,com,back⟩ := ih hg ⟨y,a,gy⟩
    refine ⟨P,j ∘ l,u,.cons hj ij pj tl,hu,fun z => (comm _).trans (congrArg i (com z)),?_⟩
    intro x a e
    obtain ⟨y,ey,gy⟩ := lift x (k a) e
    obtain ⟨z,ez,uz⟩ := back y a gy
    exact ⟨z,(congrArg j ez).trans ey,uz⟩

/-- A tower followed by a terminal affine block. Pins on a transported
algebra use a sum label, including labels restricted to subalgebras. -/
structure AffineFlag (A : StrategyCarrier m) (n : Nat) where
  tip : StrategyCarrier m
  inc : tip → A
  steps : Tower inc n
  pin : Set tip
  affine : SumFiber tip.op pin

namespace AffineFlag

def before (F : AffineFlag A n) : Set A := Set.range F.inc
def chosen (F : AffineFlag A n) : Set A := F.inc '' F.pin

def terminal (A : StrategyCarrier m) {U : Set A} (lin : SumFiber A.op U) : AffineFlag A 0 :=
  ⟨A,id,.nil A,U,lin⟩

theorem chosen_before (F : AffineFlag A n) : F.chosen ⊆ F.before := by
  rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩

theorem pull (F : AffineFlag A n) {f : X → A} (hf : Admissible f) (hit : (f ⁻¹' F.before).Nonempty) :
    ∃ G : AffineFlag X n, G.before = f ⁻¹' F.before ∧ G.chosen = f ⁻¹' F.chosen := by
  obtain ⟨x,a,e⟩ := hit
  obtain ⟨P,j,g,t,hg,comm,lift⟩ := F.steps.pull hf ⟨x,a,e.symm⟩
  let G : AffineFlag X n := ⟨P,j,t,g ⁻¹' F.pin,F.affine.preimage hg.hom⟩
  refine ⟨G,Set.ext (fun b => ?_),Set.ext (fun b => ?_)⟩
  · exact ⟨fun ⟨z,ez⟩ => ez ▸ ⟨g z,(comm z).symm⟩,
      fun ⟨a,e⟩ => by obtain ⟨z,ez,_⟩ := lift b a e.symm; exact ⟨z,ez⟩⟩
  · exact ⟨fun ⟨z,hz,ez⟩ => ez ▸ ⟨g z,hz,(comm z).symm⟩,
      fun ⟨a,ha,e⟩ => by obtain ⟨z,ez,gz⟩ := lift b a e.symm; exact ⟨z,(congrArg (· ∈ F.pin) gz).mpr ha,ez⟩⟩

end AffineFlag
end ZhukCSP.StrategyCarrier
