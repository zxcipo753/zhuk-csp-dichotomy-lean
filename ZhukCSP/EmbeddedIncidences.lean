import ZhukCSP.RootIncidenceTransport
import ZhukCSP.RenamedBridgeRoutes
import ZhukCSP.MarkedComponentReindex

namespace ZhukCSP.Simplified

/-- A copy of a set of variables inside a larger network, with the same
values and coordinate operations at the copied variables. -/
structure VariableCopy {V W A : Type} (D : Domains V A) (E : Domains W A)
    (op : ∀ v, Op (DomainAt D v) n) (op' : ∀ v, Op (DomainAt E v) n) where
  var : V ↪ W
  dom : ∀ v a, (var v,a) ∈ E ↔ (v,a) ∈ D
  operation : ∀ v x, (op' (var v) x).val = (op v (fun j => ⟨(x j).val,(dom v _).mp (x j).property⟩)).val

namespace VariableCopy

variable {V W A J : Type} {D : Domains V A} {E : Domains W A}
    {w : ∀ v, Op (DomainAt D v) (m+2)} {w' : ∀ v, Op (DomainAt E v) (m+2)}
    (u : VariableCopy D E w w')

def value (v : V) : DomainAt E (u.var v) ≃ DomainAt D v :=
  ⟨fun x => ⟨x.val,(u.dom _ _).mp x.property⟩,fun x => ⟨x.val,(u.dom _ _).mpr x.property⟩,
    fun _ => rfl,fun _ => rfl⟩

theorem hom (v : V) : AlgHom (singleAlg (w' (u.var v))) (singleAlg (w v)) (u.value v) :=
  fun _ x => Subtype.ext (u.operation v x)

noncomputable def liftCongruences (c : ∀ v, Congruence (singleAlg (w v))) (s : W) :
    Congruence (singleAlg (w' s)) := by
  classical exact if h : ∃ v, u.var v = s then h.choose_spec ▸ (c h.choose).pull (u.hom h.choose)
    else equalityCongruence _

theorem lift_at (c : ∀ v, Congruence (singleAlg (w v))) (v : V) :
    u.liftCongruences c (u.var v) = (c v).pull (u.hom v) := by
  classical
  let h : ∃ x, u.var x = u.var v := ⟨v,rfl⟩
  have ident (x y : V) (e : u.var x = u.var y) :
      (e ▸ (c x).pull (u.hom x) : Congruence (singleAlg (w' (u.var y)))) = (c y).pull (u.hom y) := by
    obtain rfl := u.var.injective e; rfl
  exact (dite_eq_left h).trans (ident _ _ h.choose_spec)

def tail (q : Table V A) (i : Fin q.arity) : (q.renameOn u.var).Tail E i ≃ q.Tail D i :=
  ⟨fun t j => u.value _ (t j),fun t j => (u.value _).symm (t j),fun _ => rfl,fun _ => rfl⟩

theorem split (q : Table V A) (i : Fin q.arity) (a b) :
    (q.renameOn u.var).splitRow E i a b ↔ q.splitRow D i (u.value _ a) (u.tail q i b) := by
  apply iff_of_eq; apply congrArg (· ∈ q.rows); funext j
  by_cases eqn : j=i
  · subst j; exact (fill_root_value _ _ _ _).trans (fill_root_value q i (u.value _ a) (u.tail q i b)).symm
  · exact (fill_tail_value _ _ _ _ eqn).trans (fill_tail_value q i (u.value _ a) (u.tail q i b) eqn).symm

noncomputable def incidences {N : J → Table V A} (H : RectangularIncidences N D w) :
    RectangularIncidences (fun r => (N r).renameOn u.var) E w' where
  con r := u.liftCongruences (H.con r)
  shared r i a b := by
    change (u.liftCongruences _ (u.var _)).r a b ↔ _
    rw [u.lift_at]
    change (H.con r _).r (u.value _ a) (u.value _ b) ↔ _
    rw [H.shared r i]
    exact ⟨fun ⟨t,ha,hb⟩ => ⟨(u.tail _ i).symm t,(u.split _ i _ _).mpr ha,(u.split _ i _ _).mpr hb⟩,
      fun ⟨t,ha,hb⟩ => ⟨u.tail _ i t,(u.split _ i _ _).mp ha,(u.split _ i _ _).mp hb⟩⟩
  rect r i _ _ _ _ h₁ h₂ h₃ := (u.split _ i _ _).mpr (H.rect r i
    ((u.split _ i _ _).mp h₁) ((u.split _ i _ _).mp h₂) ((u.split _ i _ _).mp h₃))

theorem connected {N : J → Table V A} (H : RectangularIncidences N D w) (conn : ConnectedIncidences H) :
    ConnectedIncidences (u.incidences H) := by
  refine ⟨?_,fun a b => Relation.ReflTransGen.mono (r := RowAdjacent H)
    (p := RowAdjacent (u.incidences H)) ?_ a b (conn.2 a b)⟩
  · rintro r _ ⟨i,rfl⟩
    change IrreducibleCongruence (u.liftCongruences _ (u.var _))
    rw [u.lift_at]
    exact (irreducible_pull_iff _ (u.value _).surjective _).mpr (conn.1 r _ ⟨i,rfl⟩)
  · rintro r s ⟨v,⟨i,hi⟩,⟨j,hj⟩,F,rf⟩
    refine ⟨u.var v,⟨i,congrArg u.var hi⟩,⟨j,congrArg u.var hj⟩,?_⟩
    change AdjacentCongruences (u.liftCongruences _ _) (u.liftCongruences _ _)
    rw [u.lift_at,u.lift_at]
    obtain ⟨G,eqn⟩ := Bridge.rename_equiv (u.value v) (u.value v) (u.hom v) (u.hom v)
      (σ := (H.con r v).pull (u.hom v)) (τ := (H.con s v).pull (u.hom v))
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) F
    exact ⟨G,fun x => (eqn x x).mpr (rf _)⟩

end VariableCopy
end ZhukCSP.Simplified
