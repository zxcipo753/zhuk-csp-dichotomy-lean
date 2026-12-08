import ZhukCSP.PolyDigitIO
import ZhukCSP.PolyFrameSize

namespace ZhukCSP.PolyFieldTape

open PolyLaws PolyLaws.Parameters PolyPreprocess PolyGaussian PolyMixed Search

variable {w : Op (Fin d) (a+2)} {D : State n d} {P : Parameters w D}
local instance (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩

/-- Original chart addresses survive each cut. Each prime has its own
instruction stack and precomputed arithmetic tapes. -/
structure Coordinates (P : Parameters w D) where
  width : Fin P.blocks → Nat
  program : ∀ i, Stack (P.p i) (P.dim i) (width i)
  address : ∀ v, (P.chart v).I → ((i : Fin P.blocks) × Fin (width i))
  modulus : ∀ v j, P.p (address v j).1 = (P.chart v).p j
  alu : ∀ i, Arithmetic (P.p i)
  decoded : ∀ i, List (ZMod (P.p i))
  alu_ok : ∀ i, alu i = arithmetic (P.p i)
  decoded_ok : ∀ i, decoded i = decoder (P.p i)
  meaning : ∀ x v j, P.eval x v j =
    ZMod.ringEquivCongr (modulus v j) ((program (address v j).1).eval (x (address v j).1) (address v j).2)

def initialCoordinates (dom : DomainsClosed (fun _ => w) D) (cols : Fin n → ChartData d)
    (ok : ∀ v, ChartExact w (fibre D v) (cols v)) : Coordinates (initial dom cols ok) := by
  let P := initial dom cols ok
  let place (v : Fin n) (j : Fin (cols v).length) : (b : Fin P.blocks) × Fin (P.dim b) :=
    ⟨blockOf cols ⟨v,j⟩,slot cols ⟨v,j⟩⟩
  let table := blockBuffer (fun v => blockBuffer (place v))
  have same v j : table v j = place v j := by simp [table,blockBuffer_eq]
  let _ (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩
  refine ⟨P.dim,fun i => .origin _,table,?_,blockBuffer (fun i => arithmetic (P.p i)),
    blockBuffer (fun i => decoder (P.p i)),by intro i; rw [blockBuffer_eq],by intro i; rw [blockBuffer_eq],?_⟩
  · intro v j; change Fin (cols v).length at j
    change P.p (table v j).1 = (entry cols ⟨v,j⟩).modulus
    rw [same v j]; exact block_prime_eq cols ⟨v,j⟩
  · intro x v j; change Fin (cols v).length at j
    have read (z : (b : Fin P.blocks) × Fin (P.dim b)) (e : z = place v j)
        (modulus : P.p z.1 = (entry cols ⟨v,j⟩).modulus) :
        P.eval x v j = ZMod.ringEquivCongr modulus (x z.1 z.2) := by cases e; rfl
    exact read _ (same v j) _

def Coordinates.read (c : Coordinates P) (x : Space P.p P.dim) (v : Fin n) (j : (P.chart v).I) :=
  let slot := c.address v j
  let out := (c.program slot.1).read (c.alu slot.1) (c.decoded slot.1) (x slot.1) slot.2
  (ZMod.ringEquivCongr (c.modulus v j) out.1,out.2)

theorem Coordinates.read_ok (c : Coordinates P) (x : Space P.p P.dim) (v : Fin n) (j : (P.chart v).I) :
    (c.read x v j).1 = P.eval x v j := by
  rw [c.meaning x v j]; simp only [Coordinates.read,c.alu_ok,c.decoded_ok,Stack.read_ok]

structure Coordinates.Bounded (c : Coordinates P) (B fuel : Nat) : Prop where
  fits : ∀ i, (c.program i).Fits B
  depth : ∀ i, (c.program i).depth+fuel ≤ B
  width : ∀ i, c.width i ≤ B

theorem Coordinates.read_bits (c : Coordinates P) (x : Space P.p P.dim) (v : Fin n) (j : (P.chart v).I)
    (cap : c.Bounded B fuel) (dim : ∀ i, P.dim i ≤ B) (pr : ∀ i, P.p i ≤ B) :
    (c.read x v j).2 ≤ 128*(B+1)^4 := by
  let i := (c.address v j).1
  have depth := cap.depth i
  simp only [Coordinates.read,c.alu_ok,c.decoded_ok]
  exact (c.program i).read_bits _ _ (cap.fits i) (dim i) (cap.width i) (by omega) (pr i)

/-- Push the actual new Gaussian descriptor onto each original coordinate
chain. The free coordinates of its family are the next inputs. -/
private def pushed (c : Coordinates P) (q : ∀ i, Plan (P.p i) (P.dim i)) :
    ∀ i, Stack (P.p i) (q i).family.dim (c.width i) :=
  blockBuffer fun (i : Fin P.blocks) => (c.program i).cut (q i)

def Coordinates.extend (c : Coordinates P) (q : ∀ i, Plan (P.p i) (P.dim i))
    (hom : ∀ i (x : Fin (a+2) → Tuple (ZMod (P.p i)) (q i).family.dim),
      (q i).family.eval (∑ j,x j) = ∑ j,(q i).family.eval (x j)) :
    Coordinates (P.substitute (fun i => (q i).family) hom) where
  width := c.width
  program := pushed c q
  address := c.address
  modulus := c.modulus
  alu := c.alu
  decoded := c.decoded
  alu_ok := c.alu_ok
  decoded_ok := c.decoded_ok
  meaning x v j := by
    simp only [substitute,buffered_eq,pushed,blockBuffer_eq,Stack.eval]
    exact c.meaning _ v j

theorem Coordinates.Bounded.extend {c : Coordinates P} (cap : c.Bounded B (fuel+1)) (q hom)
    (dim : ∀ i, P.dim i ≤ B) : (c.extend q hom).Bounded B fuel := by
  refine ⟨fun i => ?_,fun i => ?_,cap.width⟩
  · simp only [Coordinates.extend,pushed,blockBuffer_eq]
    let _ : Fact (P.p i).Prime := ⟨P.prime i⟩
    exact Stack.Fits.cut (q := q i) (cap.fits i) (dim i)
  · simp only [Coordinates.extend,pushed,blockBuffer_eq,Stack.depth]
    let _ : Fact (P.p i).Prime := ⟨P.prime i⟩
    have lim := cap.depth i
    exact (by omega : (c.program i).depth+1+fuel ≤ B)

end ZhukCSP.PolyFieldTape
