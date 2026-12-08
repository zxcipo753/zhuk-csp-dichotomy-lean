import ZhukCSP.Absorption
import ZhukCSP.Consistency
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases

namespace ZhukCSP

def meetAlg (A : Type) [SemilatticeInf A] : Alg (oneOpSig 2) A :=
  singleAlg (fun t : Tuple A 2 => t 0 ⊓ t 1)

private theorem meet_term {A X : Type} [SemilatticeInf A] (t : Term (oneOpSig 2) X) (x y : X → A) :
    t.eval (meetAlg A) (fun i => x i ⊓ y i) = t.eval (meetAlg A) x ⊓ t.eval (meetAlg A) y := by
  induction t with
  | var => rfl
  | app s ts ih =>
    change (_ ⊓ _) = (_ ⊓ _) ⊓ (_ ⊓ _)
    exact (congrArg₂ (· ⊓ ·) (ih (0 : Fin 2)) (ih (1 : Fin 2))).trans (by ac_rfl)

theorem binary_meet_downward [SemilatticeInf A] {U D : Set A} (h : Absorbs (meetAlg A) 2 U D)
    {a b : A} (ha : a ∈ D) (hb : b ∈ U) (hab : a ≤ b) : a ∈ U := by
  obtain ⟨_,hud,hu,_,t,ht⟩ := h
  have ha' := ht ![a,b] 0 (by intro i; fin_cases i <;> first | exact ha | exact hud hb)
    (by intro i hi; fin_cases i <;> simp_all)
  have hb' := ht ![b,a] 1 (by intro i; fin_cases i <;> first | exact ha | exact hud hb)
    (by intro i hi; fin_cases i <;> simp_all)
  have hc := hu () ![t.eval (meetAlg A) ![a,b],t.eval (meetAlg A) ![b,a]]
    (by intro i; fin_cases i <;> first | exact ha' | exact hb')
  change t.eval _ _ ⊓ t.eval _ _ ∈ U at hc
  rw [← meet_term] at hc
  have he : (fun i : Fin 2 => ![a,b] i ⊓ ![b,a] i) = fun _ => a := by
    funext i; fin_cases i <;> simp [inf_eq_left.mpr hab,inf_eq_right.mpr hab]
  rw [he,term_idem (M := meetAlg A) (fun _ x => inf_idem x)] at hc
  exact hc

/-- In a finite meet-semilattice the meet of each surviving domain gives a solution.
Nullary constraints require a separate test since they have no projections. -/
theorem meet_domain_solution [Fintype A] [SemilatticeInf A] {net : J → Table V A}
    {D : Domains V A} (hc : OneConsistent net D)
    (closed : ∀ r, ∀ x ∈ (net r).rows, ∀ y ∈ (net r).rows, x ⊓ y ∈ (net r).rows)
    (nullary : ∀ r, (net r).arity = 0 → (net r).rows.Nonempty)
    (hne : ∀ v, ∃ a, (v,a) ∈ D)
    (hd : ∀ v a b, (v,a) ∈ D → (v,b) ∈ D → (v,a ⊓ b) ∈ D) :
    ∃ s, NetworkSolution net D s ∧ ∀ v a, (v,a) ∈ D → s v ≤ a := by
  classical
  let F (v : V) := Finset.univ.filter (fun a : A => (v,a) ∈ D)
  have mem v a : a ∈ F v ↔ (v,a) ∈ D := by simp [F]
  have ne v : (F v).Nonempty := by obtain ⟨a,ha⟩ := hne v; exact ⟨a,(mem _ _).mpr ha⟩
  let s v := (F v).inf' (ne v) id
  have bound v a (ha : (v,a) ∈ D) : s v ≤ a := Finset.inf'_le id ((mem _ _).mpr ha)
  have hs : InDomain s D := fun v => Finset.inf'_induction (ne v) id
    (fun a ha b hb => hd v a b ha hb) (fun a ha => (mem v a).mp ha)
  refine ⟨s,⟨hs,fun r => ?_⟩,bound⟩
  let q := net r
  by_cases hq : q.arity = 0
  · obtain ⟨t,ht⟩ := nullary r hq
    have he : s ∘ q.scope = t := funext (fun i => by have := i.isLt; omega)
    change s ∘ q.scope ∈ q.rows
    rw [he]; exact ht
  · have pos : 0 < q.arity := Nat.pos_of_ne_zero hq
    have : Nonempty (Fin q.arity) := ⟨⟨0,pos⟩⟩
    have supports (i : Fin q.arity) := hc _ (hs (q.scope i)) r i rfl
    choose t ht he using supports
    let z := Finset.univ.inf' Finset.univ_nonempty t
    have hz : z ∈ q.rows := Finset.inf'_induction Finset.univ_nonempty t
      (closed r) (fun i _ => (ht i).1)
    have heq : z = s ∘ q.scope := by
      funext i
      change (Finset.univ.inf' _ t) i = _
      rw [Finset.inf'_apply]
      exact le_antisymm ((Finset.inf'_le (fun j => t j i) (Finset.mem_univ i)).trans_eq (he i))
        (Finset.le_inf' _ _ (fun j _ => bound _ _ ((ht j).2.1 i)))
    change s ∘ q.scope ∈ q.rows
    rw [← heq]; exact hz

/-- Simultaneous restriction to arbitrary nonempty binary absorbing subsets is safe in the
meet-semilattice case. The restricted global assignment is the least solution. -/
theorem binary_absorbing_meet_reduction [Fintype A] [SemilatticeInf A] {net : J → Table V A}
    {D : Domains V A} (hc : OneConsistent net D)
    (closed : ∀ r, ∀ x ∈ (net r).rows, ∀ y ∈ (net r).rows, x ⊓ y ∈ (net r).rows)
    (nullary : ∀ r, (net r).arity = 0 → (net r).rows.Nonempty)
    (U : V → Set A) (hne : ∀ v, (U v).Nonempty)
    (abs : ∀ v, Absorbs (meetAlg A) 2 (U v) {a | (v,a) ∈ D}) :
    ∃ s, NetworkSolution net D s ∧ ∀ v, s v ∈ U v := by
  have nd (v : V) := (hne v).mono (abs v).2.1
  have hd v a b (ha : (v,a) ∈ D) (hb : (v,b) ∈ D) : (v,a ⊓ b) ∈ D :=
    (abs v).2.2.2.1 () ![a,b] (by intro i; fin_cases i <;> first | exact ha | exact hb)
  obtain ⟨s,hs,hl⟩ := meet_domain_solution hc closed nullary nd hd
  refine ⟨s,hs,fun v => ?_⟩
  obtain ⟨b,hb⟩ := hne v
  exact binary_meet_downward (abs v) (hs.1 v) hb (hl v b ((abs v).2.1 hb))

end ZhukCSP
