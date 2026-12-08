import ZhukCSP.CoverClassSpectra
import ZhukCSP.TreeOccurrences

namespace ZhukCSP.Simplified

/-- Literal copies of original constraints and equality between two occurrences
of a variable. Equal parent columns use the same child in each literal copy. -/
inductive TreeAtom (net : J → Table V A) (f : W → V) : Type
  | copy (r : J) (port : Fin (net r).arity → W) (name : ∀ j, f (port j) = (net r).scope j)
      (same : ∀ i j, (net r).scope i = (net r).scope j → port i = port j)
  | tie (u v : W) (name : f u = f v)

namespace TreeAtom

variable {J V W A : Type} {net : J → Table V A} {f : W → V}

def Holds (s : W → A) : TreeAtom net f → Prop
  | .copy r port _ _ => (s ∘ port) ∈ (net r).rows
  | .tie u v _ => s u = s v

noncomputable def table [Fintype A] : TreeAtom net f → Table W A
  | .copy r port _ _ => ⟨(net r).arity,port,(net r).rows⟩
  | .tie u v _ => by classical exact ⟨2,![u,v],Finset.univ.filter (fun z => z 0 = z 1)⟩

theorem satisfied [Fintype A] (c : TreeAtom net f) (s : W → A) : c.table.Satisfied s ↔ c.Holds s := by
  classical
  cases c with
  | copy => rfl
  | tie u v same =>
    exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

def evidence [Fintype A] (D : Domains V A) (E : Domains W A)
    (dom : ∀ w a, (w,a) ∈ E ↔ (f w,a) ∈ D) (c : TreeAtom net f) :
    CoverRow f net D c.table E := by
  cases c with
  | copy r p n h =>
    refine .weak r id n (fun i j e => h i j ((n i).symm.trans (e.trans (n j)))) ?_
    exact fun t ht => ⟨ht.1,fun i => (dom _ _).mpr ((n i).symm ▸ ht.2.1 i),
      fun i j e => ht.2.2 i j ((n i).symm.trans ((congrArg f e).trans (n j)))⟩
  | tie u v n =>
    refine .diagonal (f u) (fun i => ?_) (fun a ha => ?_)
    · fin_cases i <;> first | rfl | exact n.symm
    · classical
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,fun i => ?_,fun _ _ _ => rfl⟩
      fin_cases i
      · exact (dom _ _).mpr ha
      · exact (dom _ _).mpr (n ▸ ha)

/-- The same finite family is a compatible expanded covering for every choice
of the parent domains and algebras. -/
def expanded [Fintype A] {K : Type} (D : Domains V A) (E : Domains W A)
    (dom : ∀ w a, (w,a) ∈ E ↔ (f w,a) ∈ D) (rows : K → TreeAtom net f) :
    ExpandedCover net D (fun k => (rows k).table) E :=
  ⟨f,dom,fun k => (rows k).evidence D E dom⟩

theorem op_values_congr {D : Domains V A} (w : ∀ u, Op (DomainAt D u) n) {u v : V} (eqn : u=v)
    {x : Fin n → DomainAt D u} {y : Fin n → DomainAt D v} (same : ∀ j, (x j).val = (y j).val) :
    (w u x).val = (w v y).val := by
  subst v
  exact congrArg (fun z => (w u z).val) (funext (fun j => Subtype.ext (same j)))

theorem closed [Fintype A] {S : StrategyStage V A m} {E : Domains W A}
    (dom : ∀ w a, (w,a) ∈ E ↔ (f w,a) ∈ S.domains)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (c : TreeAtom net f)
    {op : ∀ w, Op (DomainAt E w) (m+2)}
    (transport : ∀ w x, (op w x).val = (S.op (f w) (fun j => ⟨(x j).val,(dom _ _).mp (x j).property⟩)).val) :
    c.table.CompatibleOn E op := by
  cases c with
  | copy r p n h =>
    intro x rows
    let y (k : Fin (m+2)) (j) : DomainAt S.domains ((net r).scope j) :=
      ⟨(x k j).val,n j ▸ (dom _ _).mp (x k j).property⟩
    have eqn (j) : (op (p j) (fun k => x k j)).val = (S.op _ (fun k => y k j)).val := by
      exact (transport _ _).trans (op_values_congr S.op (n j) (fun _ => rfl))
    exact (funext eqn).symm ▸ cl r y rows
  | tie u v n =>
    classical
    intro x rows
    have eqn (k) : (x k (0 : Fin 2)).val = (x k (1 : Fin 2)).val := (Finset.mem_filter.mp (rows k)).2
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    change (op u (fun k => x k (0 : Fin 2))).val = (op v (fun k => x k (1 : Fin 2))).val
    exact (transport u _).trans ((op_values_congr S.op n eqn).trans (transport v _).symm)

end TreeAtom
end ZhukCSP.Simplified
