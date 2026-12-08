import ZhukCSP.PolyNonlinearEntry
import ZhukCSP.PolyBitCost
import ZhukCSP.PolyParameterBasis
import ZhukCSP.PolyCoordinateSweep

namespace ZhukCSP.PolyExamples

open Search Gaussian

def paritySignature : Signature := { Sym := Bool, ar := fun _ => 2 }

def parity : PolyAffine.Language paritySignature (fun _ : Fin 1 => 2) (fun _ => 1) where
  rows b _ := [⟨#v[1,1],if (show Bool from b) = true then 1 else 0⟩]

def parityInput : List (Atom paritySignature (Fin 2)) := [.rel false ![0,1],.rel true ![0,1]]

theorem contradictory_parity : PolyAffine.decide parity parityInput = false := by
  decide +kernel

def primes : Fin 2 → Nat := ![2,3]

instance primeAt (i : Fin 2) : Fact (primes i).Prime := by fin_cases i <;> exact ⟨by decide⟩

def mixedSignature : Signature := { Sym := Unit, ar := fun _ => 1 }

def mixed : PolyAffine.Language mixedSignature primes (fun _ => 1) where
  rows _ i := [⟨#v[1],if i = 0 then 1 else 2⟩]

def mixedInput : List (Atom mixedSignature (Fin 2)) := [.eq 0 1,.rel () ![1]]

theorem mixed_satisfiable : PolyAffine.decide mixed mixedInput = true := by
  decide +kernel

/-- Both prime quotients of the seven-argument sum are needed to separate
all pairs on the six-element carrier. -/
theorem mixed_kernel (a b : ZMod 2 × ZMod 3) :
    (PolyLinear.intersection (sumOp 7)).r a b ↔ a = b := by
  let f : PolyLinear.Coordinate (sumOp (K := ZMod 2 × ZMod 3) 7) :=
    ⟨2,by decide,Prod.fst,fun x => ⟨(x,0),rfl⟩,fun x => map_sum (AddMonoidHom.fst (ZMod 2) (ZMod 3)) x Finset.univ⟩
  let g : PolyLinear.Coordinate (sumOp (K := ZMod 2 × ZMod 3) 7) :=
    ⟨3,by decide,Prod.snd,fun x => ⟨(0,x),rfl⟩,fun x => map_sum (AddMonoidHom.snd (ZMod 2) (ZMod 3)) x Finset.univ⟩
  exact ⟨fun h => Prod.ext (h f) (h g),fun e => e ▸ (PolyLinear.intersection _).refl _⟩

def unary : Input 1 2 := [⟨1,![0],{![0]}⟩]

theorem projected_table : (PolyProjection.project unary[0] Finset.univ (fun _ => false)).arity = 0 := by
  decide +kernel

theorem supported_pin : PolyProjection.queryDom (PolyProjection.pairs unary Finset.univ)
    Finset.univ 0 0 = {(0,0)} := by decide +kernel

theorem excluded_pin : PolyProjection.queryDom (PolyProjection.pairs unary Finset.univ)
    Finset.univ 0 1 = ∅ := by decide +kernel

theorem singleton_reduction :
    (PolyIrreducibility.run (fun _ _ => true) unary Finset.univ).1 = {(0,0)} := by decide +kernel

theorem search_unary :
    PolySolve.search (fun _ => none) (fun x : Tuple (Fin 2) 2 => min (x 0) (x 1)) [] 3 unary Finset.univ =
      some true := by decide +kernel

/-- Inconsistent binary parity constraints on the same two variables. -/
def parityTables : Input 2 2 :=
  [⟨2,![0,1],{![0,0],![1,1]}⟩,⟨2,![0,1],{![0,1],![1,0]}⟩]

theorem search_rejects_parity :
    PolySolve.search (fun _ => none) (fun x : Tuple (Fin 2) 3 => x 0+x 1+x 2)
      [] 3 parityTables Finset.univ = some false := by decide +kernel

/-- The six residues encode the two prime coordinates by reduction modulo
two and three. The requirements in this example select residue five. -/
def crtTables : Input 1 6 :=
  [⟨1,![0],Finset.univ.filter (fun t => (t 0).val % 2 = 1)⟩,
   ⟨1,![0],Finset.univ.filter (fun t => (t 0).val % 3 = 2)⟩]

theorem search_accepts_crt :
    PolySolve.search (fun _ => none) (fun x : Tuple (Fin 6) 2 => min (x 0) (x 1))
      [] 7 crtTables Finset.univ = some true := by decide +kernel

/-- A coordinate-subset oracle for the affine line x+y=1 over F₂. -/
def parityMask : PolyCoordinate.Oracle 2 2 := fun I y =>
  decide (∀ i ∈ I, y i = (![0,1] : Tuple (ZMod 2) 2) i) ||
  decide (∀ i ∈ I, y i = (![1,0] : Tuple (ZMod 2) 2) i)

theorem recovered_parity_row :
    ((PolyCoordinate.learnAll parityMask).map List.length = some 1) ∧
    ((PolyCoordinate.learnAll parityMask).getD []).all
      (fun r => decide (r.dot ![0,1] = r.rhs ∧ r.dot ![1,1] ≠ r.rhs)) = true := by decide +kernel



def ternaryParity : Input 3 2 := [⟨3,![0,1,2],{![0,0,0],![0,1,1],![1,0,1],![1,1,0]}⟩]
def parityCuts (D : Finset (Fin 2)) : Option (DomainCut (Fin 2)) :=
  if D.card = 2 then some ⟨.affine,{0}⟩ else none

theorem ternary_parity_solvable : Sat ternaryParity Finset.univ := by
  refine ⟨fun _ => 0,fun _ => Finset.mem_univ _,?_⟩
  unfold Table.Satisfied
  decide +kernel

set_option maxRecDepth 8192 in
theorem search_ternary_parity : PolySolve.search parityCuts (fun x : Tuple (Fin 2) 3 => x 0+x 1+x 2) [] 3 ternaryParity Finset.univ = some true := by decide +kernel

end ZhukCSP.PolyExamples
