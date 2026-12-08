import ZhukCSP.LiteralCornerWitness

namespace ZhukCSP.CornerNetwork

variable {J L X H A : Type} [Fintype (Var X H)] [Fintype A]
    {N : J → Table X A} {U : L → Table (X ⊕ H) A} {D : Domains (X ⊕ H) A}

/-- Solve the literal replacement from an exterior tuple and its three
independent interior extensions. Every original private variable left
unused by the replacement receives a value from the middle solution. -/
theorem replaced_of_corners (cut : Set X) (a b : (x : X) → DomainAt D (.inl x))
    (out : ∀ j, (N j).Satisfied (fun x => (a x).val))
    (rows : ∀ r : Fin 3, (fun x => if side cut r x then b x else a x) ∈ boundaryRelation U D) :
    ∃ s, NetworkSolution (replaced N U cut) (variableDomains parent D) s := by
  classical
  choose z hz using rows
  let s : Var X H → A := Sum.elim (fun q => if q.1 then (b q.2).val else (a q.2).val)
    (fun q => (z (q.1.getD 1) q.2).val)
  refine ⟨s,fun v => ?_,fun k => ?_⟩
  · apply mem_variableDomains.mpr
    rcases v with ⟨tag,x⟩ | ⟨o,h⟩
    · cases tag with | false => exact (a x).property | true => exact (b x).property
    · exact (z (o.getD 1) h).property
  · cases k with
    | inl j => exact out j
    | inr k =>
      have eqn : s ∘ copySite cut k.1 = Sum.elim
          (fun x => (if side cut k.1 x then b x else a x).val) (fun h => (z k.1 h).val) := by
        funext v; cases v with
        | inl x => dsimp [copySite,s]; cases side cut k.1 x <;> rfl
        | inr => rfl
      exact (congrArg (U k.2).Satisfied eqn).mpr (hz k.1 k.2)

theorem replaced_of_corner (cut : Set X) {a : (x : X) → DomainAt D (.inl x)}
    (out : ∀ j, (N j).Satisfied (fun x => (a x).val))
    (corner : a ∈ cornerExtension cut (boundaryRelation U D)) :
    ∃ s, NetworkSolution (replaced N U cut) (variableDomains parent D) s := by
  classical
  obtain ⟨b,first,mid,last⟩ := corner
  apply replaced_of_corners cut a b out
  intro r
  fin_cases r
  · exact (show (fun x => if side cut 0 x then b x else a x) = spliceTuple cut a b from
      funext fun x => by by_cases h : x ∈ cut <;> simp [side,spliceTuple,h]).symm ▸ first
  · simpa [side] using mid
  · exact (show (fun x => if side cut 2 x then b x else a x) = spliceTuple cut b a from
      funext fun x => by by_cases h : x ∈ cut <;> simp [side,spliceTuple,h]).symm ▸ last

end ZhukCSP.CornerNetwork
