import ZhukCSP.CrucialCoverTransformations

namespace ZhukCSP

variable {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (H : RectangularIncidences net D w)

def RowAdjacent (r s : J) := ∃ v, (net r).mentions v ∧ (net s).mentions v ∧
  AdjacentCongruences (H.con r v) (H.con s v)

theorem rowAdjacent_symm {r s} (h : RowAdjacent H r s) : RowAdjacent H s r := by
  obtain ⟨v,o,p,F,refl⟩ := h
  exact ⟨v,p,o,F.flip,refl⟩

/-- Connected component of the graph of rectangular constraints adjacent
at a common incidence, in the sense of Zhuk §6. -/
def incidenceComponent (r : J) : Set J := {s | Relation.ReflTransGen (RowAdjacent H) r s}

theorem incidenceComponent_closed {r s t : J} (hs : s ∈ incidenceComponent H r)
    (edge : RowAdjacent H s t) : t ∈ incidenceComponent H r := hs.tail edge

theorem incidenceComponent_not_fragmented (root : J) :
    ¬ Fragmented (fun r : incidenceComponent H root => net r.val) := by
  rintro ⟨U,⟨_,hu,r,i,rfl⟩,⟨_,hv,s,j,rfl⟩,cut⟩
  let Ω := incidenceComponent H root
  have spread (P : V → Prop) (same : ∀ k : Ω, ∀ i j, P ((net k.val).scope i) → P ((net k.val).scope j))
      (base : ∀ i, P ((net root).scope i)) {k} (path : Relation.ReflTransGen (RowAdjacent H) root k) :
      ∀ i, P ((net k).scope i) := by
    induction path with
    | refl => exact base
    | tail prev edge ih =>
      have live := prev.tail edge
      obtain ⟨_,⟨a,ea⟩,⟨b,eb⟩,_⟩ := edge
      exact fun i => same ⟨_,live⟩ b i ((congrArg P (ea.trans eb.symm)).mp (ih a))
  have same (k : Ω) (i j) : (net k.val).scope i ∈ U ↔ (net k.val).scope j ∈ U := by
    rcases cut k with h | h
    · exact ⟨fun _ => h j,fun _ => h i⟩
    · exact ⟨fun x => (h i x).elim,fun x => (h j x).elim⟩
  rcases cut ⟨root,.refl⟩ with yes | no
  · exact hv (spread (· ∈ U) (fun k i j => (same k i j).mp) yes s.property j)
  · exact (spread (· ∉ U) (fun k i j h z => h ((same k i j).mpr z)) no r.property i) hu

def MinimalIncidence (r : J) (v : V) := (net r).mentions v ∧
  ∀ k, (net k).mentions v → ConLe (H.con k v) (H.con r v) → ConLe (H.con r v) (H.con k v)

/-- Minimize the actual binary relation. Finiteness of the value domain
suffices even when different rows induce the same congruence. -/
theorem minimal_incidence_below [Fintype A] {r v} (occ : (net r).mentions v) :
    ∃ k, MinimalIncidence H k v ∧ ConLe (H.con k v) (H.con r v) := by
  let graph (k : J) : Set (DomainAt D v × DomainAt D v) := {p | (H.con k v).r p.1 p.2}
  let P (U : Set (DomainAt D v × DomainAt D v)) := ∃ k, (net k).mentions v ∧ graph k = U
  obtain ⟨U,sub,min⟩ := exists_minimal_subset (P := P) (U := graph r) ⟨r,occ,rfl⟩
  obtain ⟨k,ok,e⟩ := min.1
  subst U
  refine ⟨k,⟨ok,fun l ol le a b h => ?_⟩,fun a b h => sub (a := (a,b)) h⟩
  have reverse : graph k ⊆ graph l := min.2 (show P (graph l) from ⟨l,ol,rfl⟩) (fun p hp => le p.1 p.2 hp)
  exact reverse (a := (a,b)) h

end ZhukCSP
