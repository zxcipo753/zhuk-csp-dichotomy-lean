import ZhukCSP.PrimCycleInput
import ZhukCSP.PolyComponents

namespace ZhukCSP.Stored
open Prim

/-- The list interpretation appears only in the specification of the component test. -/
def network (qs : Vector (Constraint n d) m) : Search.Input n d :=
  List.ofFn (fun i => (qs.get i).table)

theorem exists_row (qs : Vector (Constraint n d) m) (P : Table (Fin n) (Fin d) → Prop) :
    (∃ i, P ((qs.get i).table)) ↔ ∃ j, P (listNetwork (network qs) j) := by
  have list (l : List (Table (Fin n) (Fin d))) :
      (∃ j, P (listNetwork l j)) ↔ ∃ x ∈ l, P x := by
    constructor
    · rintro ⟨i,h⟩; exact ⟨l.get i, l.get_mem i, h⟩
    · rintro ⟨x,hx,h⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
      exact ⟨i,h⟩
  rw [list]
  simp [network]

def incident (q : Constraint n d) (D : Board n d Bool) (x y : Point n d) :=
  Prim.someIndex q.arity fun i =>
    Prim.both (Prim.seq (Prim.read q.scope i) (Prim.equal x.1)) fun _ =>
      Prim.someIndex q.arity fun j =>
        Prim.both (Prim.seq (Prim.read q.scope j) (Prim.equal y.1)) fun _ =>
          q.support D i j x.2 y.2

theorem incident_spec (q : Constraint n d) (D : Board n d Bool) (x y : Point n d) :
    (incident q D x y).1 = true ↔ ∃ i j t, q.table.Valid (domainSet D) t ∧
      (q.table.scope i,t i) = x ∧ (q.table.scope j,t j) = y := by
  simp only [incident, Prim.someIndex_spec, Prim.both_spec, Constraint.support_spec]
  change (∃ i, (Prim.equal x.1 (q.scope.get i)).1 = true ∧ ∃ j,
    (Prim.equal y.1 (q.scope.get j)).1 = true ∧ _) ↔ _
  simp only [Prim.equal_spec]
  constructor
  · rintro ⟨i,ui,j,vj,t,ht,hi,hj⟩
    exact ⟨i,j,t,ht,Prod.ext ui.symm hi,Prod.ext vj.symm hj⟩
  · rintro ⟨i,j,t,ht,hi,hj⟩
    exact ⟨i,(congrArg Prod.fst hi).symm,j,(congrArg Prod.fst hj).symm,t,ht,
      congrArg Prod.snd hi,congrArg Prod.snd hj⟩

def incidentBound (k r : Nat) := 2+k*(3+(2+k*(3+supportBound k r+6))+6)

theorem incident_cost (q : Constraint n d) (D : Board n d Bool) (x y : Point n d) :
    (incident q D x y).2 ≤ incidentBound q.arity q.tuples.length := by
  apply Prim.someIndex_cost
  intro i
  apply (Prim.both_cost _ _).trans
  apply Nat.add_le_add_left
  apply Prim.someIndex_cost
  intro j
  exact (Prim.both_cost _ _).trans (Nat.add_le_add_left (q.support_cost D i j _ _) 3)

def adjacent (qs : Vector (Constraint n d) m) (D : Board n d Bool) :=
  tabPairs n d fun x y => Prim.someIndex m fun i => Prim.seq (Prim.read qs i) fun q => incident q D x y

theorem adjacent_spec (qs : Vector (Constraint n d) m) (D : Board n d Bool) (x y : Point n d) :
    (pairAt (adjacent qs D).1 x y).1 = true ↔ PolyComponents.Edge (network qs) (domainSet D) x y := by
  rw [adjacent, pairAt_tab, Prim.someIndex_spec]
  change (∃ i, (incident (qs.get i) D x y).1 = true) ↔ _
  simp only [incident_spec]
  exact exists_row qs (fun q => ∃ i j t, q.Valid (domainSet D) t ∧ (q.scope i,t i) = x ∧ (q.scope j,t j) = y)

def adjBound (n m d k r : Nat) := boardBound n d (boardBound n d (2+m*((1+incidentBound k r)+6)))

theorem adjacent_cost (qs : Vector (Constraint n d) m) (D : Board n d Bool) (b : Bounded qs k r) :
    (adjacent qs D).2 ≤ adjBound n m d k r := by
  apply tabPairs_cost
  intro x y
  apply Prim.someIndex_cost
  intro i
  apply Nat.add_le_add_left
  apply (incident_cost (qs.get i) D x y).trans
  obtain ⟨hk,hr⟩ := b i
  unfold incidentBound supportBound validBound
  gcongr

def flipped (p : Prim Bool) := Prim.seq p Prim.negate

theorem flipped_spec (p : Prim Bool) : (flipped p).1 = true ↔ ¬ p.1 = true := by
  change (!p.1) = true ↔ _; cases p.1 <;> decide

def removeRoot (D : Board n d Bool) (root : Point n d) :=
  board n d fun x => Prim.both (atCell D x) fun _ =>
    flipped (Prim.both (Prim.equal x.1 root.1) (fun _ => Prim.equal x.2 root.2))

theorem removeRoot_spec (D : Board n d Bool) (root : Point n d) :
    domainSet (removeRoot D root).1 = (domainSet D).erase root := by
  ext x
  rw [domain_mem, removeRoot, at_board, Finset.mem_erase, domain_mem]
  simp only [Prim.both_spec, flipped_spec, Prim.equal_spec]
  exact ⟨fun ⟨hd,h⟩ => ⟨fun e => h ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩,hd⟩,
    fun ⟨h,hd⟩ => ⟨hd,fun ⟨u,v⟩ => h (Prod.ext u v)⟩⟩

/-- Breadth-first propagation by levels, retaining the as-yet unreached vertices. -/
def floodPass (G : PairBoard n d) (D X : Board n d Bool) :=
  board n d fun y => Prim.both (atCell X y) fun _ =>
    Prim.every n fun i => Prim.every d fun j =>
      Prim.whenTrue (Prim.both (atCell D (i,j)) (fun _ => flipped (atCell X (i,j)))) fun _ =>
        flipped (pairAt G (i,j) y)

theorem floodPass_spec (qs : Vector (Constraint n d) m) (D X : Board n d Bool) :
    domainSet (floodPass (adjacent qs D).1 D X).1 = PolyComponents.step (network qs) (domainSet D) (domainSet X) := by
  ext y
  rw [domain_mem, floodPass, at_board]
  simp only [Prim.both_spec, Prim.every_spec, Prim.whenTrue_spec, flipped_spec, adjacent_spec]
  constructor
  · rintro ⟨hy,h⟩
    exact Finset.mem_filter.mpr ⟨(domain_mem X y).mpr hy,
      fun ⟨i,j⟩ hd hx => h i j ⟨(domain_mem D _).mp hd,fun z => hx ((domain_mem X _).mpr z)⟩⟩
  · intro hy
    obtain ⟨mem,h⟩ := Finset.mem_filter.mp hy
    exact ⟨(domain_mem X y).mp mem, fun i j ⟨hd,hx⟩ =>
      h (i,j) ((domain_mem D _).mpr hd) (fun z => hx ((domain_mem X _).mp z))⟩

def flood (qs : Vector (Constraint n d) m) (D : Board n d Bool) (root : Point n d) := do
  let G ← adjacent qs D
  let X ← removeRoot D root
  let fuel ← Prim.mul n d
  Prim.iterate (floodPass G D) fuel X

theorem flood_spec (qs : Vector (Constraint n d) m) (D : Board n d Bool) (root : Point n d) :
    domainSet (flood qs D root).1 = (PolyComponents.outside (network qs) (domainSet D) root).1 := by
  let g := fun X => (PolyComponents.step (network qs) (domainSet D) X,1)
  have sub (X) : (g X).1 ⊆ X := Finset.filter_subset ..
  have cap : (domainSet (removeRoot D root).1).card ≤ n*d := by
    simpa using (domainSet (removeRoot D root).1).card_le_univ
  exact (bounded_descent _ _ g sub (floodPass_spec qs D) _ _ cap).trans
    (congrArg (fun X => (FiniteDescent.run g sub X).1) (removeRoot_spec D root))

def floodPassBound (n d : Nat) := boardBound n d (3+(1+n*(1+d*(12+5)+5)))

theorem floodPass_cost (G : PairBoard n d) (D X : Board n d Bool) :
    (floodPass G D X).2 ≤ floodPassBound n d := by
  apply board_cost
  intro y
  apply (Prim.both_cost _ _).trans
  apply Nat.add_le_add_left
  apply Prim.every_cost
  intro i
  apply Prim.every_cost
  intro j
  have cond : (Prim.both (atCell D (i,j)) (fun _ => flipped (atCell X (i,j)))).2 ≤ 6 := Prim.both_cost ..
  exact (Prim.whenTrue_cost _ _).trans (Nat.add_le_add_right (Nat.add_le_add_right cond 1) 5)

def floodBound (n m d k r : Nat) :=
  adjBound n m d k r + (boardBound n d 7 + (1+(1+n*d*(floodPassBound n d+4))))

theorem flood_cost (qs : Vector (Constraint n d) m) (D : Board n d Bool) (root : Point n d)
    (b : Bounded qs k r) : (flood qs D root).2 ≤ floodBound n m d k r := by
  have rm : (removeRoot D root).2 ≤ boardBound n d 7 := by
    apply board_cost; intro x
    have both : (Prim.both (Prim.equal x.1 root.1) (fun _ => Prim.equal x.2 root.2)).2 ≤ 3 := Prim.both_cost ..
    exact (Prim.both_cost _ _).trans (Nat.add_le_add_left (Nat.add_le_add_right both 1) 3)
  exact Nat.add_le_add (adjacent_cost qs D b) (Nat.add_le_add rm (Nat.add_le_add_left
    (Prim.iterate_cost _ _ _ _ (floodPass_cost _ _)) 1))

theorem fixed_flood_polynomial (d k r : Nat) : PolyBound (fun n m => floodBound n m d k r) := by
  unfold floodBound adjBound floodPassBound boardBound
  repeat' first | exact bound_const _ | exact bound_vars | exact bound_rows | apply bound_add | apply bound_mul

end ZhukCSP.Stored
