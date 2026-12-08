import ZhukCSP.Dispatch
import ZhukCSP.AffineStrategyDomains

namespace ZhukCSP.StrategyStage

variable {V A : Type} [Fintype A]

/-- A proper pin eligible for the nonlinear strategy theorem at this stage. -/
def NonlinearChoice (S : StrategyStage V A m) : Prop :=
  ∃ (K : StrategyKind (m+2)), K ≠ .linear ∧ (K = .pc → PCStage S.op) ∧
    ∃ (v : V) (B : Set (DomainAt S.domains v)), B.Nonempty ∧ B ≠ Set.univ ∧ K.Block (S.op v) B

theorem exclusions_of_no_choice {S : StrategyStage V A m} (no : ¬ S.NonlinearChoice) : PCStage S.op := by
  constructor
  · intro v B abs ne
    by_contra pr
    obtain ⟨_,le,cl,all,t,h⟩ := abs
    exact no ⟨.binary t,(fun e => nomatch e),(fun e => nomatch e),v,B,ne,pr,⟨ne,le,cl,all,h⟩⟩
  · intro v B central ne
    by_contra pr
    exact no ⟨.central,(fun e => nomatch e),(fun e => nomatch e),v,B,ne,pr,central⟩

/-- In the remaining branch of the four-type theorem every nontrivial
coordinate admits a surjective prime-sum coordinate. Consequently the
prime-kernel class through any prescribed value is proper. -/
theorem proper_class_of_no_choice {S : StrategyStage V A m} (no : ¬ S.NonlinearChoice)
    {u} [Nontrivial (DomainAt S.domains u)] (a : DomainAt S.domains u) :
    {b | (primeKernel (S.op u)).r b a} ≠ Set.univ := by
  classical
  have elig := exclusions_of_no_choice no
  rcases fourTypes_finite (S.special u) with ⟨B,ne,pr,h⟩ | ⟨B,ne,pr,h⟩ |
      ⟨C,fc,nc,v,f,onto,hom,pc⟩ | ⟨p,hp,f,onto,hom⟩
  · exact (pr (elig.1 u B h ne)).elim
  · exact (pr (elig.2 u B h ne)).elim
  · have hv := special_wnu_image (S.special u) hom onto
    have lift {B : Set C} (ne : B.Nonempty) : (f ⁻¹' B).Nonempty := by
      obtain ⟨b,hb⟩ := ne; obtain ⟨x,rfl⟩ := onto b; exact ⟨x,hb⟩
    have reflect {B : Set C} (eqn : f ⁻¹' B = Set.univ) : B = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun b => by obtain ⟨x,rfl⟩ := onto b; exact Set.eq_univ_iff_forall.mp eqn x
    have bf : BinaryFree (singleAlg v) := fun B h ne =>
      reflect (elig.1 u _ (preimage_absorbs hom h) (lift ne))
    have cf : CenterFree v := fun B h ne =>
      reflect (elig.2 u _ (central_preimage (S.special u) hom onto h) (lift ne))
    obtain ⟨b,ne,pr⟩ := proper_fibre onto
    exact (no ⟨.pc,(fun e => nomatch e),fun _ => elig,u,_,ne,pr,pc_hom_fiber hv hom onto pc bf cf b⟩).elim
  · let _ : Fact p.Prime := ⟨hp⟩
    intro eqn
    have all (x) := Set.eq_univ_iff_forall.mp eqn x p f onto (fun _ t => hom t)
    obtain ⟨x,hx⟩ := onto 0
    obtain ⟨y,hy⟩ := onto 1
    exact zero_ne_one (hx.symm.trans ((all x).trans ((all y).symm.trans hy)))

end ZhukCSP.StrategyStage
