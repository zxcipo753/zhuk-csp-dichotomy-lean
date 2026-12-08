import ZhukCSP.PolyMixedEquations

namespace ZhukCSP.PolyAffine

open Gaussian

/-- A block equation may involve any coordinates of that prime, including
several coordinates of the same variable. Input scopes can repeat. -/
structure Language (S : Signature) (p dim : Fin k → Nat) where
  rows : (r : S.Sym) → (i : Fin k) → List (Row (ZMod (p i)) (S.ar r * dim i))

variable {k : Nat} {p dim : Fin k → Nat} [hp : ∀ i, Fact (p i).Prime] {S : Signature}

def localVector (x : Tuple (PolyMixed.Space p dim) h) (i : Fin k) :
    Tuple (ZMod (p i)) (h * dim i) := fun j =>
  let uv := finProdFinEquiv.symm j
  x uv.1 i uv.2

def Language.template (L : Language S p dim) : Template S (PolyMixed.Space p dim) where
  rel r x := ∀ i, Satisfies (L.rows r i) (localVector x i)

def eqRow (q N : Nat) [Fact q.Prime] (u v : Fin N) : Row (ZMod q) N :=
  scatter ![u,v] ⟨#v[1,-1],0⟩

theorem eqRow_spec (q N : Nat) [Fact q.Prime] (u v : Fin N) (x) :
    (eqRow q N u v).dot x = (eqRow q N u v).rhs ↔ x u = x v := by
  change (scatter _ _).dot x = 0 ↔ _
  rw [scatter_dot]
  simp only [Row.dot,Fin.sum_univ_two]
  change 1*x u+(-1)*x v = 0 ↔ _
  simpa only [one_mul,neg_mul,← sub_eq_add_neg] using (sub_eq_zero : x u - x v = 0 ↔ x u = x v)

def atomRows (L : Language S p dim) (a : Atom S (Fin n)) (i : Fin k) :
    List (Row (ZMod (p i)) (n * dim i)) :=
  match a with
  | .eq u v => (List.finRange (dim i)).map fun j =>
      eqRow _ _ (finProdFinEquiv (u,j)) (finProdFinEquiv (v,j))
  | .rel r scope => (L.rows r i).map (scatter (fun j =>
      let uv := finProdFinEquiv.symm j
      finProdFinEquiv (scope uv.1,uv.2)))

theorem atomRows_spec (L : Language S p dim) (a : Atom S (Fin n)) (x : Fin n → PolyMixed.Space p dim) :
    (∀ i, Satisfies (atomRows L a i) (localVector x i)) ↔ a.eval L.template x := by
  cases a with
  | eq u v =>
    simp only [atomRows,Satisfies,List.forall_mem_map,List.mem_finRange,forall_const,eqRow_spec,
      localVector,Equiv.symm_apply_apply,Atom.eval]
    exact ⟨fun h => funext fun i => funext (h i),fun e i j => congrFun (congrFun e i) j⟩
  | rel r scope =>
    unfold atomRows Atom.eval Language.template Satisfies
    simp only [List.forall_mem_map,scatter_dot]
    have eqn i : localVector x i ∘ (fun j : Fin (S.ar r * dim i) =>
        finProdFinEquiv (scope (finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2)) =
        localVector (x ∘ scope) i := by funext j; simp [localVector]
    simp only [eqn]; rfl

def system (L : Language S p dim) (qs : List (Atom S (Fin n))) (i : Fin k) :=
  qs.flatMap (fun a => atomRows L a i)

def decide (L : Language S p dim) (qs : List (Atom S (Fin n))) : Bool :=
  (List.finRange k).all fun i => (solve (n*dim i) (system L qs i)).isSome

theorem decide_iff (L : Language S p dim) (qs : List (Atom S (Fin n))) :
    decide L qs = true ↔ ∃ s, ∀ a ∈ qs, a.eval L.template s := by
  simp only [decide,List.all_eq_true,List.mem_finRange,forall_const,solve_isSome_iff]
  constructor
  · rintro h
    choose x hx using h
    let s (v : Fin n) (i : Fin k) (j : Fin (dim i)) := x i (finProdFinEquiv (v,j))
    refine ⟨s,fun a ha => (atomRows_spec L a s).mp ?_⟩
    intro i r hr
    have eqn : localVector s i = x i := by
      funext j; exact congrArg (x i) (finProdFinEquiv.apply_symm_apply j)
    rw [eqn]; exact hx i r (List.mem_flatMap.mpr ⟨a,ha,hr⟩)
  · rintro ⟨s,hs⟩ i
    refine ⟨localVector s i,fun r hr => ?_⟩
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hr
    exact (atomRows_spec L a s).mpr (hs a ha) i r hm

theorem decide_instance (L : Language S p dim) (I : Instance S (Fin n)) (rows : List I.Row)
    (cover : ∀ j, j ∈ rows) :
    decide L (rows.map I.atom) = true ↔ Solvable L.template I := by
  rw [decide_iff]
  exact exists_congr fun s => ⟨fun h j => h _ (List.mem_map.mpr ⟨j,cover j,rfl⟩),
    fun h _ ha => by obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha; exact h j⟩

end ZhukCSP.PolyAffine
