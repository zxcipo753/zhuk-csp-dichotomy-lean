import ZhukCSP.OccurrenceFormulas

namespace ZhukCSP.StrategyStage

/-- A finite occurrence formula with two distinguished endpoints. -/
structure PathFormula (S : StrategyStage V A m) (u v : V) extends OccurrenceFormula S where
  start : Pos
  finish : Pos
  start_label : label start = u
  finish_label : label finish = v

namespace PathFormula

variable {V A : Type} {S : StrategyStage V A m} {u v w : V}

def Connects (P : PathFormula S u v) (D : Domains V A) (a b : A) :=
  ∃ x, P.Holds D x ∧ x P.start = a ∧ x P.finish = b

def point (S : StrategyStage V A m) (u : V) : PathFormula S u u :=
  ⟨⟨Unit,inferInstance,fun _ => u,Set.univ,fun _ _ _ => trivial⟩,(),(),rfl,rfl⟩

theorem point_connects (D : Domains V A) (a b : A) :
    (point S u).Connects D a b ↔ a = b ∧ (u,a) ∈ D :=
  ⟨fun ⟨_,h,l,r⟩ => ⟨l.symm.trans r,l ▸ h.2 ()⟩,fun ⟨e,h⟩ => ⟨fun _ => a,⟨trivial,fun _ => h⟩,rfl,e⟩⟩

def join (P : PathFormula S u v) (Q : PathFormula S v w) : PathFormula S u w where
  Pos := P.Pos ⊕ Q.Pos
  finite := inferInstanceAs (Fintype (P.toOccurrenceFormula.Pos ⊕ Q.toOccurrenceFormula.Pos))
  label := Sum.elim P.label Q.label
  rows := {x | (x ∘ Sum.inl) ∈ P.rows ∧ (x ∘ Sum.inr) ∈ Q.rows ∧ x (.inl P.finish) = x (.inr Q.start)}
  closed := fun s x h => ⟨P.closed s (fun k i => x k (.inl i)) (fun k => (h k).1),
    Q.closed s (fun k i => x k (.inr i)) (fun k => (h k).2.1),
    OccurrenceFormula.op_value_eq (P.finish_label.trans Q.start_label.symm) (fun k => (h k).2.2)⟩
  start := .inl P.start
  finish := .inr Q.finish
  start_label := P.start_label
  finish_label := Q.finish_label

theorem join_connects (P : PathFormula S u v) (Q : PathFormula S v w) (D : Domains V A) (a b : A) :
    (P.join Q).Connects D a b ↔ ∃ c, P.Connects D a c ∧ Q.Connects D c b := by
  constructor
  · rintro ⟨x,⟨⟨p,q,e⟩,fit⟩,ha,hb⟩
    exact ⟨_,⟨x ∘ Sum.inl,⟨p,fun i => fit (.inl i)⟩,ha,e⟩,x ∘ Sum.inr,⟨q,fun i => fit (.inr i)⟩,rfl,hb⟩
  · rintro ⟨c,⟨x,h,ha,hc⟩,y,k,hd,hb⟩
    exact ⟨Sum.elim x y,⟨⟨h.1,k.1,hc.trans hd.symm⟩,Sum.rec h.2 k.2⟩,ha,hb⟩

def equalEnds (P : PathFormula S u u) : OccurrenceFormula S where
  Pos := P.Pos
  finite := P.finite
  label := P.label
  rows := {x ∈ P.rows | x P.start = x P.finish}
  closed := fun s x h => ⟨P.closed s x (fun k => (h k).1),
    OccurrenceFormula.op_value_eq (P.start_label.trans P.finish_label.symm) (fun k => (h k).2)⟩

theorem equalEnds_output (P : PathFormula S u u) (D : Domains V A) (a : A) :
    P.equalEnds.Output D (fun _ : Unit => P.start) (fun _ => a) ↔ P.Connects D a a :=
  ⟨fun ⟨x,⟨⟨h,e⟩,d⟩,f⟩ => ⟨x,⟨h,d⟩,f (),e.symm.trans (f ())⟩,
    fun ⟨x,h,l,r⟩ => ⟨x,⟨⟨h.1,l.trans r.symm⟩,h.2⟩,fun _ => l⟩⟩

end PathFormula
end ZhukCSP.StrategyStage
