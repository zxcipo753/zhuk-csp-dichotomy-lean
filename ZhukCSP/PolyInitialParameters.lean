import ZhukCSP.PolyChartDecode
import ZhukCSP.PolySolveLinear

namespace ZhukCSP.PolyPreprocess

open Search PolyLaws PolyMixed

abbrev Place (cols : Fin n → ChartData d) := (v : Fin n) × Fin (cols v).length

def places (cols : Fin n → ChartData d) : List (Place cols) :=
  (List.finRange n).flatMap (fun v => (List.finRange (cols v).length).map (Sigma.mk v))

def entry (cols : Fin n → ChartData d) (t : Place cols) := (cols t.1).get t.2

def characteristics (cols : Fin n → ChartData d) :=
  ((places cols).map (fun t => (entry cols t).modulus)).dedup

theorem mem_places (t : Place cols) : t ∈ places cols :=
  List.mem_flatMap.mpr ⟨t.1,List.mem_finRange _,List.mem_map.mpr ⟨t.2,List.mem_finRange _,rfl⟩⟩

def atIndex [BEq A] [LawfulBEq A] (xs : List A) (a : A) (ha : a ∈ xs) : Fin xs.length :=
  ⟨xs.idxOf a,List.idxOf_lt_length_of_mem ha⟩

theorem get_atIndex [BEq A] [LawfulBEq A] (xs : List A) (a : A) (ha : a ∈ xs) :
    xs.get (atIndex xs a ha) = a := List.idxOf_get _

def blockOf (cols : Fin n → ChartData d) (t : Place cols) : Fin (characteristics cols).length :=
  atIndex _ (entry cols t).modulus (List.mem_dedup.mpr (List.mem_map.mpr ⟨t,mem_places t,rfl⟩))

theorem block_prime_eq (cols : Fin n → ChartData d) (t : Place cols) :
    (characteristics cols).get (blockOf cols t) = (entry cols t).modulus := get_atIndex ..

def group (cols : Fin n → ChartData d) (b : Fin (characteristics cols).length) :=
  (places cols).filter (fun t => (entry cols t).modulus == (characteristics cols).get b)

def slot (cols : Fin n → ChartData d) (t : Place cols) : Fin (group cols (blockOf cols t)).length :=
  atIndex _ t (List.mem_filter.mpr ⟨mem_places t,beq_iff_eq.mpr (block_prime_eq cols t).symm⟩)

theorem group_slot (cols : Fin n → ChartData d) (t : Place cols) :
    (group cols (blockOf cols t)).get (slot cols t) = t := get_atIndex ..

variable {w : Op (Fin d) m} {D : State n d}

def initial (dom : DomainsClosed (fun _ => w) D) (cols : Fin n → ChartData d)
    (ok : ∀ v, ChartExact w (fibre D v) (cols v)) : Parameters w D where
  closed := dom
  chart v := decode dom v (cols v) (ok v)
  minimal v := decode_minimal dom v (cols v) (ok v)
  blocks := (characteristics cols).length
  p := (characteristics cols).get
  prime b := by
    have h := List.mem_dedup.mp ((characteristics cols).get_mem b)
    obtain ⟨t,_,e⟩ := List.mem_map.mp h
    rw [← e]; exact ((ok t.1).choose_spec.2.1 _ ((cols t.1).get_mem t.2)).1
  distinct := List.nodup_iff_injective_get.mp (List.nodup_dedup ..)
  dim i := (group cols i).length
  eval x v j := ZMod.ringEquivCongr (block_prime_eq cols ⟨v,j⟩) (x (blockOf cols ⟨v,j⟩) (slot cols ⟨v,j⟩))
  hom _ _ _ := map_sum .. 

def encodeAssignment (cols : Fin n → ChartData d) (s : DomainAssignment D) (b : Fin (characteristics cols).length)
    (j : Fin (group cols b).length) : ZMod ((characteristics cols).get b) :=
  let t := (group cols b).get j
  ((entry cols t).residues.get (s t.1).val : Nat)

theorem initial_covers (dom : DomainsClosed (fun _ => w) D) (cols : Fin n → ChartData d)
    (ok : ∀ v, ChartExact w (fibre D v) (cols v)) (s : DomainAssignment D) :
    let P := initial dom cols ok
    ∀ v, (P.chart v).read (s v) = P.eval (encodeAssignment cols s) v := by
  intro P v; funext j
  let t : Place cols := ⟨v,j⟩
  change (((entry cols t).residues.get (s v).val : Nat) : ZMod _) =
    (ZMod.ringEquivCongr (block_prime_eq cols t)) (encodeAssignment cols s _ _)
  let read (z : Place cols) := (entry cols z).residues.get (s z.1).val
  simp only [encodeAssignment,map_natCast]
  exact congrArg (fun z => (read z : ZMod (entry cols t).modulus)) (group_slot cols t).symm

theorem initial_sat (dom : DomainsClosed (fun _ => w) D) (cols : Fin n → ChartData d)
    (ok : ∀ v, ChartExact w (fibre D v) (cols v)) (qs : Input n d) :
    (∃ x, (initial dom cols ok).Lifts qs x) ↔ Sat qs D := by
  constructor
  · rintro ⟨x,y,rows,_⟩; exact ⟨y.values,fun v => (y v).property,rows⟩
  · rintro ⟨s,doms,rows⟩; let y : DomainAssignment D := fun v => ⟨s v,doms v⟩
    exact ⟨encodeAssignment cols y,y,rows,initial_covers dom cols ok y⟩

end ZhukCSP.PolyPreprocess
