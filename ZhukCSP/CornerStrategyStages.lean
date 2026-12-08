import ZhukCSP.ProjectedStrategyDescent
import ZhukCSP.AffineCornerCompletion

namespace ZhukCSP

variable {P V A : Type}

/-- Select one occurrence at each boundary position. The false copy is
exposed and the true copy is existential in the three-copy formula. -/
def readSide {B : P → Type} (side : P → Bool)
    (z : (j : Bool × P) → B j.2) (i : P) : B i := z (side i,i)

noncomputable def cornerSide (L : Set P) (i : P) : Bool := by classical exact decide (i ∉ L)

def cornerRows (R : Set (P → A)) (L : Set P) : Set (Bool × P → A) :=
  {z | readSide (cornerSide L) z ∈ R ∧ readSide (fun _ => true) z ∈ R ∧
    readSide (fun i => !(cornerSide L i)) z ∈ R}

theorem cornerRows_diagonal {R : Set (P → A)} {x} (hx : x ∈ R) (L : Set P) :
    x ∘ Prod.snd ∈ cornerRows R L := ⟨hx,hx,hx⟩

theorem cornerRows_subdirect {R : Set (P → A)} {label : P → V} {S : StrategyStage V A m}
    (sd : S.SubdirectAt label R) (L : Set P) : S.SubdirectAt (label ∘ Prod.snd) (cornerRows R L) := by
  obtain ⟨x,hx,fit⟩ := sd.1
  refine ⟨⟨_,cornerRows_diagonal hx L,fun j => fit j.2⟩,fun j a => ?_⟩
  obtain ⟨y,hy,fy,e⟩ := sd.2 j.2 a
  exact ⟨_,cornerRows_diagonal hy L,fun k => fy k.2,e⟩

theorem cornerRows_closed {R : Set (P → A)} {label : P → V} {S : StrategyStage V A m}
    (cl : S.ClosedAt label R) (L : Set P) : S.ClosedAt (label ∘ Prod.snd) (cornerRows R L) := by
  intro s x hx
  exact ⟨cl s (fun j => readSide (cornerSide L) (x j)) (fun j => (hx j).1),
    cl s (fun j => readSide (fun _ => true) (x j)) (fun j => (hx j).2.1),
    cl s (fun j => readSide (fun i => !(cornerSide L i)) (x j)) (fun j => (hx j).2.2)⟩

theorem cornerRows_of_corners {R : Set (P → A)} {L : Set P} {x y : P → A}
    (first : spliceTuple L x y ∈ R) (middle : y ∈ R) (lastRow : spliceTuple L y x ∈ R) :
    (fun j : Bool × P => if j.1 then y j.2 else x j.2) ∈ cornerRows R L := by
  classical
  let z (j : Bool × P) := if j.1 then y j.2 else x j.2
  have eq₁ : readSide (cornerSide L) z = spliceTuple L x y := by
    funext i; by_cases h : i ∈ L <;> simp [readSide,z,cornerSide,spliceTuple,h]
  have eq₂ : readSide (fun i => !(cornerSide L i)) z = spliceTuple L y x := by
    funext i; by_cases h : i ∈ L <;> simp [readSide,z,cornerSide,spliceTuple,h]
  exact ⟨eq₁ ▸ first,middle,eq₂ ▸ lastRow⟩

theorem cornerRows_typed {R : Set (P → A)} {L : Set P} {S : StrategyStage V A m} {label : P → V}
    {z : Bool × P → A} (hz : z ∈ cornerRows R L) (fits : S.Fits (label ∘ Prod.snd) z) :
    (fun i => (⟨z (false,i),fits (false,i)⟩ : DomainAt S.domains (label i))) ∈
      cornerExtension L {x | (fun i => (x i).val) ∈ R} := by
  classical
  let x (i) : DomainAt S.domains (label i) := ⟨z (false,i),fits (false,i)⟩
  let y (i) : DomainAt S.domains (label i) := ⟨z (true,i),fits (true,i)⟩
  have eq₁ : (fun i => (spliceTuple L x y i).val) = readSide (cornerSide L) z := by
    funext i; by_cases h : i ∈ L <;> simp [readSide,cornerSide,spliceTuple,x,y,h]
  have eq₂ : (fun i => (spliceTuple L y x i).val) = readSide (fun i => !(cornerSide L i)) z := by
    funext i; by_cases h : i ∈ L <;> simp [readSide,cornerSide,spliceTuple,x,y,h]
  exact ⟨y,(congrArg (· ∈ R) eq₁).mpr hz.1,hz.2.1,(congrArg (· ∈ R) eq₂).mpr hz.2.2⟩

end ZhukCSP
