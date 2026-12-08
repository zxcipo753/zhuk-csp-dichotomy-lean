import ZhukCSP.AffineRowSeparation
import ZhukCSP.Theorem44PrimeIncidence

namespace ZhukCSP.Simplified

theorem prime_character_onto [AddCommGroup G] {p : Nat} (hp : p.Prime) (f : G →+ ZMod p)
    {a b : G} (ne : f a ≠ f b) : Function.Surjective f := by
  let _ : Fact p.Prime := ⟨hp⟩
  let H := f.range.toZModSubmodule p
  have nz : f (a-b) ≠ 0 := by rwa [map_sub,sub_ne_zero]
  exact fun z => (show z ∈ H by
    simpa only [smul_eq_mul,div_mul_cancel₀ z nz] using H.smul_mem (z/f (a-b)) (show f (a-b) ∈ H from ⟨_,rfl⟩))

variable {net : J → Table V A} {D : Domains V A}

/-- Other rows are supplied by the weakened assignment at each parameter. -/
theorem parameters_of_local_equation {r : J} {G Q L K : Type*}
    (read : DomainAssignment D → Q) (φ : G → Q) (localRead : (net r).Local D → L) (project : Q → L)
    (commutes : ∀ x, localRead ((net r).view x) = project (read x))
    (f : L → K) (c : K) (eqn : (net r).typedRows D = {x | f (localRead x) = c})
    (others : ∀ g, ∃ x : DomainAssignment D, read x = φ g ∧ ∀ j, j ≠ r → (net j).Satisfied x.values) :
    {g | ∃ x ∈ tableSolutions net D, read x = φ g} = {g | f (project (φ g)) = c} := by
  ext a
  constructor
  · rintro ⟨z,hz,ez⟩
    exact (congrArg f ((commutes z).trans (congrArg project ez))).symm.trans ((Set.ext_iff.mp eqn _).mp (hz r))
  · intro sat
    obtain ⟨z,ez,rest⟩ := others a
    have row : (net r).view z ∈ (net r).typedRows D := (Set.ext_iff.mp eqn _).mpr
      ((congrArg f ((commutes z).trans (congrArg project ez))).trans sat)
    refine ⟨z,fun s => ?_,ez⟩
    by_cases e : s = r
    · subst s; exact row
    · exact rest s e

/-- Case 1 of Theorem 44. When a row misses a local parameter fibre,
its prime equation and the actual witnesses for its weakening determine
the entire parameter set, including exterior or repeated variables. -/
theorem empty_row_hyperplane [Fintype A] [AddCommGroup G] [AddCommGroup Q] [AddCommGroup L] [Finite L]
    {w : ∀ v, Op (DomainAt D v) (m+2)} (r : J)
    (cl : (net r).CompatibleOn D w) (read : DomainAssignment D → Q) (φ : G →+ Q)
    (localRead : (net r).Local D → L) (project : Q →+ L)
    (commutes : ∀ x, localRead ((net r).view x) = project (read x))
    (hom : AlgHom (singleAlg (piOp fun l => w ((net r).scope l))) (singleAlg (sumOp (m+2))) localRead)
    (hi : Idempotent (sumOp (K := L) (m+2))) {d : Nat} (sq : Squarefree d) (kill : ∀ z : L, d • z = 0)
    (g₀ : G) (blocked : project (φ g₀) ∉ localRead '' (net r).typedRows D)
    (weak : ∀ g, ∃ x : DomainAssignment D, read x = φ g ∧ (∀ j, j ≠ r → (net j).Satisfied x.values) ∧
      ((net r).cover w).Satisfied x.values) :
    let U := {g | ∃ x ∈ tableSolutions net D, read x = φ g}
    U = ∅ ∨ ∃ p, p.Prime ∧ ∃ (f : G →+ ZMod p) (c : ZMod p), Function.Surjective f ∧ U = {g | f g = c} := by
  classical
  intro U
  by_cases empty : U = ∅
  · exact Or.inl empty
  obtain ⟨g,x,hx,ex⟩ := Set.nonempty_iff_ne_empty.mpr empty
  obtain ⟨y,ey,_,cover⟩ := weak g₀
  have cv := ((net r).mem_onScope _ ((net r).view y)).mp cover
  have ey' := (commutes y).trans (congrArg project ey)
  have miss : localRead ((net r).view y) ∉ localRead '' (net r).typedRows D := by rwa [ey']
  have live : ((net r).typedRows D).Nonempty := ⟨(net r).view x,hx r⟩
  let v := piOp (fun l : Fin (net r).arity => w ((net r).scope l))
  have closed : IsSubuniverse (singleAlg v) ((net r).typedRows D) := fun _ z hz => cl z hz
  obtain ⟨p,hp,h,c,_,eqn,apart⟩ := critical_row_equation (v := v) (read := localRead)
    (R := (net r).typedRows D) (z := (net r).view y) sq kill closed hom hi live cv miss
  let f := (h.comp project).comp φ
  have eqU : U = {a | f a = c} := parameters_of_local_equation read φ localRead project commutes h c eqn
    (fun a => by obtain ⟨z,ez,rest,_⟩ := weak a; exact ⟨z,ez,rest⟩)
  have yes : f g = c := (Set.ext_iff.mp eqU g).mp ⟨x,hx,ex⟩
  have no : f g₀ ≠ c := fun he => apart ((congrArg h ey').trans he)
  exact Or.inr ⟨p,hp,f,c,prime_character_onto (a := g₀) (b := g) hp f (fun e => no (e.trans yes)),eqU⟩

end ZhukCSP.Simplified
