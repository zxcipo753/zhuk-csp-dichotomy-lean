import ZhukCSP.PolySolverBitCost
import ZhukCSP.HardnessVerifier

namespace ZhukCSP.PolyExplicit

open Search PolyPreprocess PolyMeter
variable {S : Signature} {t : Nat}

/-- An input relation names a template symbol by a bounded number. Its
scope contains materialized variable numbers. -/
inductive Row (symbols : Fin t ≃ S.Sym) (n : Nat) where
  | rel (i : Fin t) (scope : Vector (Fin n) (S.ar (symbols i)))
  | eq (x y : Fin n)

def Row.atom {symbols : Fin t ≃ S.Sym} : Row symbols n → Atom S (Fin n)
  | .rel i scope => .rel (symbols i) scope.get
  | .eq x y => .eq x y

def instanceOf {symbols : Fin t ≃ S.Sym} (xs : Vector (Row symbols n) m) : Instance S (Fin n) where
  Row := Fin m
  atom i := (xs.get i).atom

/-- Prepare all relation tables and the equality diagonal once per
template. The dependent array stores one indexed table per symbol. -/
structure Tables (symbols : Fin t ≃ S.Sym) (d : Nat) where
  entries : Vector ((i : Fin t) × Finset (Tuple (Fin d) (S.ar (symbols i)))) t
  tag : ∀ i, (entries.get i).1 = i
  diagonal : Finset (Tuple (Fin d) 2)

def Tables.get {symbols : Fin t ≃ S.Sym} (book : Tables symbols d) (i : Fin t) :=
  cast (congrArg (fun j => Finset (Tuple (Fin d) (S.ar (symbols j)))) (book.tag i)) (book.entries.get i).2

private theorem at_ofFn (f : Fin h → A) (i : Fin h) : (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  rw [Vector.getElem_ofFn]

/-- Every semantic atom has a stored representation. Constructing it evaluates
each coordinate of the supplied scope. -/
theorem Row.atom_surjective (symbols : Fin t ≃ S.Sym) (n : Nat) :
    Function.Surjective (Row.atom (symbols := symbols) (n := n)) := by
  intro atom
  cases atom with
  | rel r scope =>
    obtain ⟨i, rfl⟩ := symbols.surjective r
    exact ⟨.rel i (Vector.ofFn scope), congrArg (Atom.rel _) (funext (at_ofFn scope))⟩
  | eq x y => exact ⟨.eq x y, rfl⟩

/-- The shared certificate and reduction interface sees precisely these atoms. -/
theorem instanceOf_indexed {symbols : Fin t ≃ S.Sym} (xs : Vector (Row symbols n) m) :
    instanceOf xs = indexedInstance (xs.map Row.atom).get := by
  have same (i : Fin m) : (xs.get i).atom = (xs.map Row.atom).get i := by
    change (xs[i.val]).atom = (xs.map Row.atom)[i.val]
    rw [Vector.getElem_map]
  exact congrArg indexedInstance (funext same)

def prepare (symbols : Fin t ≃ S.Sym) (T : Template S (Fin d)) (rel : ∀ r, DecidablePred (T.rel r)) :
    Tables symbols d where
  entries := Vector.ofFn (fun i => ⟨i,@Finset.filter _ (T.rel (symbols i)) (rel _) Finset.univ⟩)
  tag i := by rw [at_ofFn]
  diagonal := Finset.univ.filter (fun v => v 0 = v 1)

theorem prepared_get (symbols : Fin t ≃ S.Sym) (T : Template S (Fin d)) (rel : ∀ r, DecidablePred (T.rel r))
    (i : Fin t) : (prepare symbols T rel).get i = @Finset.filter _ (T.rel (symbols i)) (rel _) Finset.univ := by
  let f (i : Fin t) := @Finset.filter _ (T.rel (symbols i)) (rel _) Finset.univ
  let b := prepare symbols T rel
  have same : b.entries.get i = ⟨i,f i⟩ := at_ofFn _ i
  have extract (z : (j : Fin t) × Finset (Tuple (Fin d) (S.ar (symbols j)))) (h : z = ⟨i,f i⟩) :
      cast (congrArg (fun j => Finset (Tuple (Fin d) (S.ar (symbols j)))) (congrArg Sigma.fst h)) z.2 = f i := by cases h; rfl
  exact extract _ same

def Tables.decode {symbols : Fin t ≃ S.Sym} (book : Tables symbols d) : Row symbols n → Table (Fin n) (Fin d)
  | .rel i scope => ⟨_,scope.get,book.get i⟩
  | .eq x y => ⟨2,![x,y],book.diagonal⟩

theorem decode_correct (symbols : Fin t ≃ S.Sym) (T : Template S (Fin d)) (rel : ∀ r, DecidablePred (T.rel r))
    (r : Row symbols n) : (prepare symbols T rel).decode r = atomTable T rel r.atom := by
  cases r with
  | eq => rfl
  | rel i scope => simp only [Tables.decode,prepared_get,Row.atom,atomTable]

def compile {symbols : Fin t ≃ S.Sym} (book : Tables symbols d) (xs : Vector (Row symbols n) m) : Input n d :=
  xs.toList.map book.decode

theorem compiled (symbols : Fin t ≃ S.Sym) (T : Template S (Fin d)) (rel : ∀ r, DecidablePred (T.rel r))
    (xs : Vector (Row symbols n) m) :
    compile (prepare symbols T rel) xs = compileInstance T rel (instanceOf xs) (List.finRange m) := by
  change xs.toList.map _ = (List.finRange m).map (fun i => atomTable T rel (xs.get i).atom)
  rw [← List.ofFn_eq_map]
  apply List.ext_getElem
  · simp
  · intro j h g
    simp only [List.getElem_map,List.getElem_ofFn]
    exact decode_correct symbols T rel _

/-- The instance-dependent arguments are a variable count and a vector
of rows. The table book belongs to the fixed template. -/
def run {symbols : Fin t ≃ S.Sym} {T : Template S (Fin d)} (book : Tables symbols d)
    (C : Catalog d) (cert : C.Valid T) (xs : Vector (Row symbols n) m) :=
  measured C cert (signatureArity S) (compile book xs) Finset.univ

theorem run_iff (symbols : Fin t ≃ S.Sym) (T : Template S (Fin d)) (rel : ∀ r, DecidablePred (T.rel r))
    (C : Catalog d) (cert : C.Valid T)
    (xs : Vector (Row symbols n) m) :
    (run (prepare symbols T rel) C cert xs).1 = true ↔ Solvable T (instanceOf xs) := by
  rw [run,measured_result,compiled,← PolySolve.decide_tables T rel C cert (instanceOf xs) (List.finRange m)]
  exact PolySolve.decide_iff T rel C cert _ _ (fun i : Fin m => List.mem_finRange i)

/-- Correctness and the polynomial internal ledger bound for a materialized
row vector. Fixed-template preparation and decoding precede this ledger. -/
theorem run_charged (symbols : Fin t ≃ S.Sym) (T : Template S (Fin d)) (rel : ∀ r, DecidablePred (T.rel r))
    (C : Catalog d) (cert : C.Valid T)
    (xs : Vector (Row symbols n) m) :
    let result := run (prepare symbols T rel) C cert xs
    (result.1 = true ↔ Solvable T (instanceOf xs)) ∧
    result.2 ≤ constant C (signatureArity S)*(n+m+1)^(exponent d (signatureArity S)) := by
  refine ⟨run_iff symbols T rel C cert xs,?_⟩
  let qs := compile (prepare symbols T rel) xs
  have ar : PolyWeakening.ArityBound (signatureArity S) qs := by
    rw [show qs = _ from compiled symbols T rel xs]; apply compiled_arity
  have length : qs.length = m := by simp [qs,compile]
  exact (measured_cost C cert qs Finset.univ ar).trans_eq (by rw [length])

theorem run_iff_indexed (symbols : Fin t ≃ S.Sym) (T : Template S (Fin d))
    (rel : ∀ r, DecidablePred (T.rel r)) (C : Catalog d) (cert : C.Valid T)
    (xs : Vector (Row symbols n) m) :
    (run (prepare symbols T rel) C cert xs).1 = true ↔
      Solvable T (indexedInstance (xs.map Row.atom).get) := by
  rw [← instanceOf_indexed]
  exact run_iff symbols T rel C cert xs

end ZhukCSP.PolyExplicit
