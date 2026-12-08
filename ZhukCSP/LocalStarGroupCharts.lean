import ZhukCSP.NormalizedStarBlocks
import ZhukCSP.NormalizedBridgeGroups

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m}

/-- The same compatible relation is read as an Abelian difference relation
in every block. Its restrictions also include the singleton blocks. -/
structure StarGroupData (X : StrategyCarrier m) where
  theta : Congruence (algebra X)
  star : ∀ a b, theta.r a b ↔ congruenceStar (equalityCongruence (algebra X)) a b
  rel : X → X → X → X → Prop
  closed : ∀ a b c d, (∀ i, rel (a i) (b i) (c i) (d i)) → rel (X.op a) (X.op b) (X.op c) (X.op d)
  support : ∀ {a b c d}, rel a b c d → theta.r a b ∧ theta.r a c ∧ theta.r a d
  charts : ∀ a, Nonempty (BridgeGroupChart {b : X // theta.r a b} (fun x y z t => rel x.val y.val z.val t.val))

/-- Build the block charts from a normalized optimal bridge. Restricting
the four coordinates to a common star block is compatible on the ambient
algebra, including when an operation mixes input rows from different blocks. -/
theorem nonrigid_star_group_data (irr : IrreducibleCongruence (equalityCongruence (algebra X)))
    (nonrigid : ¬ RigidDiagonal (equalityCongruence (algebra X))) : Nonempty (StarGroupData X) := by
  classical
  obtain ⟨θ,star⟩ := nonrigid_star_congruence irr nonrigid
  obtain ⟨H,_,diag⟩ := exists_optimal_bridge irr
  let K := H.comp H.flip irr
  let R (a b c d : X) := K.rel (a,b) (c,d) ∧ θ.r a b ∧ θ.r a c ∧ θ.r a d
  refine ⟨⟨θ,star,R,?_,fun h => h.2,fun a => ?_⟩⟩
  · intro a b c d rows
    exact ⟨K.closed () (fun i => (a i,b i)) (fun i => (c i,d i)) (fun i => (rows i).1),
      θ.compat () a b (fun i => (rows i).2.1),θ.compat () a c (fun i => (rows i).2.2.1),
      θ.compat () a d (fun i => (rows i).2.2.2)⟩
  · let B := congruenceBlock θ a
    let _ : Nonempty B.alg := ⟨⟨a,θ.refl a⟩⟩
    have within (u v : B.alg) : θ.r u.val v.val := θ.trans (θ.symm u.property) v.property
    have full (u v : B.alg) := (star _ _).mp (within u v)
    let F := restrict_diagonal_bridge H irr B (fun u v => (diag _ _).mpr (star_le_optimal irr nonrigid (full u v)))
    obtain ⟨G⟩ := normalized_bridge_group B.alg.special F full
    refine ⟨⟨G.group,fun u v s t => ?_⟩⟩
    exact (show R u.val v.val s.val t.val ↔ F.rel u v s t from
      ⟨And.left,fun h => ⟨h,within u v,within u s,within u t⟩⟩).trans (G.difference u v s t)

end ZhukCSP.Simplified

