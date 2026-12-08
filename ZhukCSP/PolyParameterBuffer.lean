import ZhukCSP.PolyMixedEquations

namespace ZhukCSP.PolyMixed

/-- Store dependent block values once, retaining their indices for the
kernel. The casts disappear during execution. -/
def blockBuffer {β : Fin k → Type} (f : ∀ i, β i) : ∀ i, β i :=
  let rows := Array.ofFn (fun i => (⟨i,f i⟩ : Sigma β))
  fun i =>
    let z := rows[i.val]'(by simp [rows])
    have tag : z.1 = i := by simp [z,rows]
    cast (congrArg β tag) z.2

theorem blockBuffer_eq {β : Fin k → Type} (f : ∀ i, β i) : blockBuffer f = f := by
  funext i
  let z := (Array.ofFn (fun j => (⟨j,f j⟩ : Sigma β)))[i.val]'(by simp)
  have same : z = ⟨i,f i⟩ := by simp [z]
  have pull (b : Sigma β) (h : b = ⟨i,f i⟩) : cast (congrArg β (congrArg Sigma.fst h)) b.2 = f i := by cases h; rfl
  exact pull z same

/-- Materialize all mixed coordinates before passing them to an older
parameter map. Reading a coordinate then uses two array indices. -/
def buffer {p dim : Fin k → Nat} (x : Space p dim) : Array (Array Nat) :=
  Array.ofFn fun i =>
    let block := x i
    Array.ofFn (fun j => (block j).val)

def buffered {p dim : Fin k → Nat} (x : Space p dim) : Space p dim :=
  let data := buffer x
  fun i j => ((data[i.val]?.getD #[])[j.val]?.getD 0 : Nat)

theorem buffered_eq {p dim : Fin k → Nat} [∀ i, Fact (p i).Prime] (x : Space p dim) :
    buffered x = x := by
  funext i j
  simp [buffered,buffer]

end ZhukCSP.PolyMixed
