import ZhukCSP.PolyPreprocess
import ZhukCSP.RestrictionPolicy

namespace ZhukCSP.PolyPreprocess

open Search

def ValidTable [Finite A] (w : Op A m) (table : Finset A → Option (DomainCut A)) :=
  (∀ D c, table D = some c →
    Eligible w D c ∧ ∀ b, Eligible w D b → priority c.kind ≤ priority b.kind) ∧
  (∀ D : Finset A, IsSubuniverse (singleAlg w) (D : Set A) → 1 < D.card → ∃ c, table D = some c)

theorem block_entry [Fintype A] {w : Op A m} {D : Finset A}
    (cl : IsSubuniverse (singleAlg w) (D : Set A)) {U : Set ↥D} {k : CutKind}
    (real : k.realizes (subOp cl) U) (ne : U.Nonempty) (proper : U ≠ Set.univ) :
    ∃ c, Eligible w D c ∧ c.kind = k := by
  classical
  let B := D.filter (fun a => ∃ h : a ∈ D, (⟨a,h⟩ : ↥D) ∈ U)
  have eqn (x : ↥D) : x.val ∈ B ↔ x ∈ U :=
    ⟨fun h => by obtain ⟨_,_,hx⟩ := Finset.mem_filter.mp h; exact hx,
      fun h => Finset.mem_filter.mpr ⟨x.property,x.property,h⟩⟩
  obtain ⟨x,hx⟩ := ne
  refine ⟨⟨k,B⟩,⟨⟨cl,(Set.ext eqn).symm ▸ real⟩,⟨_,(eqn x).mpr hx⟩,
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,fun e => proper ?_⟩⟩,rfl⟩
  exact Set.eq_univ_iff_forall.mpr (fun y => (eqn y).mp (e.ge y.property))

structure Candidate (n d : Nat) where
  v : Fin n
  cut : DomainCut (Fin d)

def Candidate.move (c : Candidate n d) : Move n d := ⟨c.v,c.cut.keep,some c.cut.kind⟩

def options (D : State n d) (table : Finset (Fin d) → Option (DomainCut (Fin d))) :=
  (List.finRange n).filterMap fun v => (table (fibre D v)).map (Candidate.mk v)

theorem listed (D : State n d) (table) (c : Candidate n d) :
    c ∈ options D table ↔ table (fibre D c.v) = some c.cut := by
  constructor
  · intro h
    obtain ⟨v,_,ha⟩ := List.mem_filterMap.mp h
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ha; exact hb
  · intro h; exact List.mem_filterMap.mpr ⟨c.v,List.mem_finRange _,by simp [h]⟩

def preferred (D : State n d) (table : Finset (Fin d) → Option (DomainCut (Fin d))) :=
  let cs := options D table
  cs.filter (fun c => decide (c.cut.kind = .binary)) ++ cs

theorem preferred_mem {D : State n d} {table} {c : Candidate n d} :
    c ∈ preferred D table ↔ c ∈ options D table := by simp [preferred]; tauto

def pick (D : State n d) (table : Finset (Fin d) → Option (DomainCut (Fin d))) :=
  let cs := preferred D table
  (cs.find? (fun c => decide (priority c.cut.kind < 2))).orElse
    (fun _ => cs.find? (fun c => decide (c.cut.kind = .pc)))

theorem picked {D : State n d} {table} {c : Candidate n d} (h : pick D table = some c) :
    table (fibre D c.v) = some c.cut ∧ c.cut.kind ≠ .affine ∧
      (c.cut.kind = .pc → ∀ b ∈ options D table, 2 ≤ priority b.cut.kind) := by
  unfold pick at h; dsimp only at h
  cases e : (preferred D table).find? (fun c => decide (priority c.cut.kind < 2)) with
  | some a =>
    rw [e] at h; cases h
    have low : priority c.cut.kind < 2 := of_decide_eq_true
      (show decide (priority c.cut.kind < 2) = true from List.find?_some (p := fun b : Candidate n d => decide (priority b.cut.kind < 2)) e)
    exact ⟨(listed ..).mp (preferred_mem.mp (List.mem_of_find?_eq_some e)),fun eqn => by simp [eqn,priority] at low,
      fun eqn => by simp [eqn,priority] at low⟩
  | none =>
    rw [e] at h
    change (preferred D table).find? _ = some c at h
    have pc : c.cut.kind = .pc := of_decide_eq_true
      (show decide (c.cut.kind = .pc) = true from List.find?_some (p := fun b : Candidate n d => decide (b.cut.kind = .pc)) h)
    exact ⟨(listed ..).mp (preferred_mem.mp (List.mem_of_find?_eq_some h)),by simp [pc],fun _ b hb => by
      have g := List.find?_eq_none.mp e b (preferred_mem.mpr hb); simp at g; omega⟩

theorem cut_premises {w : Op (Fin d) m} {qs : Input n d} {D : State n d} {table}
    (good : ValidTable w table) (hw : SpecialWNU w) (dom : DomainsClosed (fun _ => w) D)
    (closed : ∀ q ∈ qs, q.ClosedRows (fun _ => w))
    (cc : CycleConsistent (listNetwork qs) D) (irr : Irreducible (listNetwork qs) D)
    {c : Candidate n d} (sel : pick D table = some c) :
    Algorithm.CutPremises qs D c.move (fun _ => w) c.cut.kind := by
  obtain ⟨atKey,_,priorityLaw⟩ := picked sel
  obtain ⟨⟨gen,ne,lt⟩,_⟩ := good.1 _ _ atKey
  refine ⟨cc,irr,fun _ => hw,dom,closed,gen,⟨ne,lt⟩,fun pc v cl => ?_⟩
  have exclude (k : CutKind) (low : priority k < 2) (U : Set ↥(fibre D v))
      (h : k.realizes (subOp cl) U) (ne : U.Nonempty) : U = Set.univ := by
    by_contra proper
    obtain ⟨b,hb,kind⟩ := block_entry cl h ne proper
    obtain ⟨e,he⟩ := good.2 _ cl (by have := Finset.card_pos.mpr hb.2.1; have := Finset.card_lt_card hb.2.2; omega)
    have hi := priorityLaw pc ⟨v,e⟩ ((listed ..).mpr he)
    have bound := (good.1 _ _ he).2 b hb
    rw [kind] at bound; exact (Nat.not_lt_of_ge (hi.trans bound)) low
  exact ⟨exclude .binary (by decide),exclude .central (by decide)⟩

end ZhukCSP.PolyPreprocess
