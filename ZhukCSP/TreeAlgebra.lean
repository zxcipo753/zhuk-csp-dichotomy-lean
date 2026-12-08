import ZhukCSP.TreePaths
import ZhukCSP.WalkAlgebra

namespace ZhukCSP.SupportTree

variable {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}

/-- Evaluate a local operation on ambient values with a proof that each
input belongs to its domain. This permits transport between equal labels. -/
def OpValue (w : ∀ v, Op (DomainAt D v) m) (v : V) (x : Tuple A m) (a : A) :=
  ∃ y : Tuple (DomainAt D v) m, (∀ k, (y k).val = x k) ∧ (w v y).val = a

theorem OpValue.unique {v x a b} (ha : OpValue w v x a) (hb : OpValue w v x b) : a = b := by
  obtain ⟨y,ey,rfl⟩ := ha
  obtain ⟨z,ez,rfl⟩ := hb
  exact congrArg (fun t => (w v t).val) (funext fun k => Subtype.ext ((ey k).trans (ez k).symm))

theorem OpValue.mem {v x a} (h : OpValue w v x a) : (v,a) ∈ D := by
  obtain ⟨y,_,rfl⟩ := h
  exact (w v y).property

theorem OpValue.agree {u v x y a b} (hu : OpValue w u x a) (hv : OpValue w v y b)
    (e : u = v) (f : x = y) : a = b := by
  subst v; subst y; exact hu.unique hv

theorem realizes_pointwise (cl : ∀ r, (net r).CompatibleOn D w) {v} (t : SupportTree net v)
    (x : Fin m → t.Pos → A) (hx : ∀ k, t.Realizes D (x k)) (y : t.Pos → A)
    (hy : ∀ p, OpValue w (t.label p) (fun k => x k p) (y p)) : t.Realizes D y := by
  induction t with
  | leaf u =>
    exact (hy ()).mem
  | meet l r hl hr =>
    refine ⟨hl _ (fun k => (hx k).1) _ (fun p => hy (.inl p)),
      hr _ (fun k => (hx k).2.1) _ (fun p => hy (.inr p)),?_⟩
    have left := hy (.inl l.root)
    have right := hy (.inr r.root)
    simp only [label,Sum.elim_inl,Sum.elim_inr,label_root] at left right
    rw [show (fun k => x k (.inl l.root)) = (fun k => x k (.inr r.root)) from
      funext (fun k => (hx k).2.2)] at left
    exact left.unique right
  | row r i kids ih =>
    have h (j) : OpValue w ((net r).scope j) (fun k => x k ⟨j,(kids j).root⟩)
        (y ⟨j,(kids j).root⟩) := by simpa only [label,label_root] using hy ⟨j,(kids j).root⟩
    let z (k : Fin m) (j : Fin (net r).arity) : DomainAt D ((net r).scope j) :=
      ⟨x k ⟨j,(kids j).root⟩,(hx k).1.2.1 j⟩
    have e (j) : (w _ (fun k => z k j)).val = y ⟨j,(kids j).root⟩ :=
      OpValue.unique ⟨fun k => z k j,fun _ => rfl,rfl⟩ (h j)
    refine ⟨⟨(funext e) ▸ cl r z (fun k => (hx k).1.1),
      fun j => (h j).mem,?_⟩,
      fun j => ih j _ (fun k => (hx k).2 j) _ (fun p => hy ⟨j,p⟩)⟩
    intro j k same
    exact (h j).agree (h k) same (funext (fun l => (hx l).1.2.2 j k same))

def relation {v} (t : SupportTree net v) (D : Domains V A) :
    Set ((p : t.Pos) → DomainAt D (t.label p)) := {z | t.Realizes D (fun p => (z p).val)}

theorem relation_closed (cl : ∀ r, (net r).CompatibleOn D w) {v} (t : SupportTree net v) :
    IsSubuniverse (singleAlg (piOp fun p => w (t.label p))) (t.relation D) :=
  fun _ x hx => t.realizes_pointwise cl _ hx _ (fun p => ⟨fun k => x k p,fun _ => rfl,rfl⟩)

def realization {v} {t : SupportTree net v} {s : t.Pos → A} (h : t.Realizes D s) : t.relation D :=
  ⟨fun p => ⟨s p,mem_of_realizes h p⟩,h⟩

def coord {v} {t : SupportTree net v} (p : t.Pos) {u} (e : t.label p = u)
    (z : t.relation D) : DomainAt D u := ⟨(z.val p).val,e ▸ (z.val p).property⟩

theorem coord_hom (cl : ∀ r, (net r).CompatibleOn D w) {v} {t : SupportTree net v}
    (p : t.Pos) {u} (e : t.label p = u) :
    AlgHom (singleAlg (subOp (t.relation_closed cl))) (singleAlg (w u)) (coord p e) := by
  subst u; exact fun _ _ => rfl

theorem coord_onto (one : OneConsistent net D) {v} {t : SupportTree net v}
    (p : t.Pos) {u} (e : t.label p = u) : Function.Surjective (coord (D := D) p e) := by
  subst u
  intro a
  obtain ⟨q,hq⟩ := t.occurrence_pair_extension one p p
  obtain ⟨b,hb⟩ := q.supports_forward one a.property
  obtain ⟨s,hs,he,_⟩ := hq _ _ hb
  exact ⟨realization hs,Subtype.ext he⟩

theorem realization_special (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ u, SpecialWNU (w u))
    {v} (t : SupportTree net v) : SpecialWNU (subOp (t.relation_closed cl)) := by
  let : Nonempty t.Pos := ⟨t.root⟩
  exact special_wnu_subOp (special_wnu_pi fun p => hw (t.label p)) _

end ZhukCSP.SupportTree
