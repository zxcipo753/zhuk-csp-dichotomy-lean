import ZhukCSP.CrucialConstraints

namespace ZhukCSP.Simplified

/-- Spectrum of a network on an arbitrary family of reductions. The
assignment witnessing a class can vary from one network to another. -/
def classSpectrum (box : Q → Set X) (rows : Set (Set X)) : Set Q :=
  {q | ∃ x ∈ box q, ∀ R ∈ rows, x ∈ R}

/-- The finite family construction in Theorem 41, structural Case 2.
Rows are assignment predicates on the original variables. Allowed rows can
be restricted to compatible weakenings of the original scopes. Each chosen
network has a private class in which every one-row weakening succeeds. -/
theorem crucial_class_family [Finite X] [Finite Q] (allowed : Set (Set X)) (box : Q → Set X)
    (classes : Set Q) (live : classes.Nonempty)
    (excluded : ∀ q ∈ classes, q ∉ classSpectrum box allowed) :
    ∃ (I : Set (Set Q)) (rows : I → Set (Set X)), I.Nonempty ∧
      (∀ i, rows i ⊆ allowed) ∧ (¬ ∃ q ∈ classes, ∀ i, q ∈ classSpectrum box (rows i)) ∧
      ∀ i, ∃ q ∈ classes, q ∉ classSpectrum box (rows i) ∧
        (∀ j, j ≠ i → q ∈ classSpectrum box (rows j)) ∧
        ∀ R ∈ rows i, ∃ x ∈ box q, x ∉ R ∧ (∀ S ∈ rows i, S ≠ R → x ∈ S) ∧
          ∀ S ∈ allowed, R ⊂ S → x ∈ S := by
  classical
  let up (N : Set (Set X)) := N ⊆ allowed ∧ ∀ R ∈ N, ∀ S ∈ allowed, R ⊆ S → S ∈ N
  let spectra : Set (Set Q) := {U | ∃ N, up N ∧ classSpectrum box N = U}
  have initial : classSpectrum box allowed ∈ spectra := ⟨allowed,⟨Set.Subset.rfl,fun _ _ _ h _ => h⟩,rfl⟩
  obtain ⟨I,inc,ne,absent,priv⟩ := exists_crucial_family spectra classes live
    (fun ⟨q,qc,h⟩ => excluded q qc (h _ initial))
  have get (i : I) : ∃ N : Set (Set X), Minimal (fun N => up N ∧ classSpectrum box N = i.val) N := by
    obtain ⟨N,good,e⟩ := inc i.property
    let ok (L : Set (Set X)) := up L ∧ classSpectrum box L = i.val
    have init : ok N := ⟨good,e⟩
    obtain ⟨P,_,p⟩ := exists_minimal_subset init
    exact ⟨P,p⟩
  choose N best using get
  let rows (i : I) := {R | Minimal (· ∈ N i) R}
  have cover (i : I) {R} (h : R ∈ N i) : ∃ S ∈ rows i, S ⊆ R := by
    obtain ⟨S,le,s⟩ := exists_minimal_subset h; exact ⟨S,s,le⟩
  have spec (i : I) : classSpectrum box (rows i) = i.val := by
    rw [← (best i).1.2]; ext q
    constructor
    · rintro ⟨x,bx,h⟩; refine ⟨x,bx,fun R hr => ?_⟩
      obtain ⟨S,hs,le⟩ := cover i hr; exact le (h S hs)
    · exact fun ⟨x,bx,h⟩ => ⟨x,bx,fun _ hs => h _ hs.1⟩
  refine ⟨I,rows,ne,fun i _ h => (best i).1.1.1 h.1,?_,fun i => ?_⟩
  · rintro ⟨q,qc,h⟩
    exact absent ⟨q,qc,fun R hr => (Set.ext_iff.mp (spec ⟨R,hr⟩) q).mp (h ⟨R,hr⟩)⟩
  obtain ⟨q,qc,out,rest,larger⟩ := priv _ i.property
  refine ⟨q,qc,(spec i).symm ▸ out,fun j hj => (spec j).symm ▸ rest _ j.property (fun e => hj (Subtype.ext e)),
    fun R r => ?_⟩
  let D := N i \ {R}
  have uD : up D := by
    refine ⟨fun _ h => (best i).1.1.1 h.1,fun T ht S hs ts => ⟨(best i).1.1.2 T ht.1 S hs ts,?_⟩⟩
    intro eqn; change S=R at eqn; subst S; exact ht.2 (ts.antisymm (r.2 ht.1 ts))
  have le : i.val ⊆ classSpectrum box D := by
    rw [← (best i).1.2]; exact fun _ ⟨x,bx,h⟩ => ⟨x,bx,fun S hs => h S hs.1⟩
  have strict : i.val ⊂ classSpectrum box D := lt_of_le_of_ne le (fun eqn =>
    ((best i).2 ⟨uD,eqn.symm⟩ (fun _ h => h.1) r.1).2 (Set.mem_singleton R))
  obtain ⟨x,bx,all⟩ := larger _ ⟨D,uD,rfl⟩ strict
  refine ⟨x,bx,?_,fun S hs diff => all _ ⟨hs.1,diff⟩,fun S hs less =>
    all _ ⟨(best i).1.1.2 R r.1 S hs less.le,ne_of_gt less⟩⟩
  intro hit; apply out
  rw [← (best i).1.2]
  exact ⟨x,bx,fun S hs => if e : S=R then e.symm ▸ hit else all S ⟨hs,e⟩⟩

end ZhukCSP.Simplified

