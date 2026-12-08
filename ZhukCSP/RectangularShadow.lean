import ZhukCSP.CongruenceTransport

namespace ZhukCSP

def Table.pairImage (q : Table V A) (D : Domains V A) (i j : Fin q.arity)
    (a : DomainAt D (q.scope i)) (b : DomainAt D (q.scope j)) :=
  ∃ z ∈ q.typedRows D, z i = a ∧ z j = b

theorem Table.pairImage_compatible (q : Table V A) {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (cl : q.CompatibleOn D w) (i j : Fin q.arity) :
    Compatible (singleAlg (w (q.scope i))) (singleAlg (w (q.scope j))) (q.pairImage D i j) := by
  intro s a b h
  choose z hz hi hj using h
  exact ⟨fun l => w _ (fun k => z k l),cl z hz,congrArg (w _) (funext hi),congrArg (w _) (funext hj)⟩

theorem pairImage_subdirect {net : J → Table V A} {D : Domains V A}
    (one : OneConsistent net D) (r : J) (i j : Fin (net r).arity) : Subdirect ((net r).pairImage D i j) := by
  have proj (l : Fin (net r).arity) (a : DomainAt D ((net r).scope l)) :
      ∃ z ∈ (net r).typedRows D, z l = a := by
    obtain ⟨t,ht,e⟩ := one _ a.property r l rfl
    exact ⟨fun k => ⟨t k,ht.2.1 k⟩,ht.1,Subtype.ext e⟩
  exact ⟨fun a => by obtain ⟨z,h,e⟩ := proj i a; exact ⟨z j,z,h,e,rfl⟩,
    fun b => by obtain ⟨z,h,e⟩ := proj j b; exact ⟨z i,z,h,rfl,e⟩⟩

/-- A strict supercongruence of the binary projection furnishes a strict
compatible weakening on the whole scope. Consequently its cylinder
contains the actual compatible cover posted by T3. -/
theorem Table.shadow_pair (q : Table V A) {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (cl : q.CompatibleOn D w) {i j : Fin q.arity} (ne : j ≠ i)
    (sd : Subdirect (q.pairImage D i j)) {σ : Congruence (singleAlg (w (q.scope i)))}
    (up : StrictCongruenceAbove (Shared (q.pairImage D i j)) σ) {y : q.Local D}
    (hy : y ∈ relationCover (singleAlg (piOp fun l => w (q.scope l))) (q.typedRows D)) :
    ∃ z ∈ q.typedRows D, σ.r (y i) (z i) ∧ y j = z j := by
  classical
  let Q : Set (q.Local D) := {v | ∃ z ∈ q.typedRows D, σ.r (v i) (z i) ∧ v j = z j}
  have closed : IsSubuniverse (singleAlg (piOp fun l => w (q.scope l))) Q := by
    intro s x hx
    choose z hz eqn eqj using hx
    exact ⟨fun l => w _ (fun k => z k l),cl z hz,σ.compat () _ _ eqn,congrArg (w _) (funext eqj)⟩
  have sub : q.typedRows D ⊆ Q := fun x hx => ⟨x,hx,σ.refl _,rfl⟩
  obtain ⟨a,a',e,miss⟩ := up.2
  obtain ⟨b,z,hz,za,zb⟩ := sd.1 a'
  let v := Function.update z i a
  have vi : v i = a := Function.update_self ..
  have vj : v j = z j := Function.update_of_ne ne ..
  have vq : v ∈ Q := ⟨z,hz,vi.symm ▸ za.symm ▸ e,vj⟩
  have out : v ∉ q.typedRows D := fun hold => miss ⟨b,⟨v,hold,vi,vj.trans zb⟩,z,hz,za,zb⟩
  exact hy Q closed (lt_of_le_of_ne sub fun eqn => out (eqn.symm ▸ vq))

/-- Across a component row, equality modulo the least strict
supercongruence propagates from an original row to its copied cover. -/
theorem Table.shadow_transports (q : Table V A) {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (cl : q.CompatibleOn D w) {i j : Fin q.arity} (ne : j ≠ i) (sd : Subdirect (q.pairImage D i j))
    (rect : RectangularAt (q.pairImage D i j))
    {σ : Congruence (singleAlg (w (q.scope i)))} {τ : Congruence (singleAlg (w (q.scope j)))}
    (ls : LeastCongruenceAbove (Shared (q.pairImage D i j)) σ)
    (lt : LeastCongruenceAbove (Shared (fun b a => q.pairImage D i j a b)) τ)
    {x y : q.Local D} (hx : x ∈ q.typedRows D)
    (hy : y ∈ relationCover (singleAlg (piOp fun l => w (q.scope l))) (q.typedRows D))
    (start : σ.r (x i) (y i)) : τ.r (x j) (y j) := by
  obtain ⟨z,hz,e,same⟩ := q.shadow_pair cl ne sd ls.1 hy
  rw [same]
  exact (least_congruence_correspondence (q.pairImage_compatible cl i j) sd rect ls lt
    ⟨x,hx,rfl,rfl⟩ ⟨z,hz,rfl,rfl⟩).mp (σ.trans start e)

end ZhukCSP
