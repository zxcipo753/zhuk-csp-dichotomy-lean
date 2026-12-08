import ZhukCSP.PolyTapeCut

namespace ZhukCSP.PolyExamples

open PolyFieldTape

private def pivotPair : Plan 3 2 :=
  .pivot ⟨encode 1,[encode 2],rfl,encode 1⟩ (.free .done)

private def pivotSingle (v : ZMod 3) : Plan 3 1 :=
  .pivot ⟨encode 1,[],rfl,encode v⟩ .done

/-- First impose x+2y=1 and then impose y=v in the remaining parameter.
The requested slot is the original first coordinate, over the field of
three elements. -/
private def sliceRead (v : ZMod 3) : ZMod 3 × Nat :=
  let chain := ((Stack.origin 2).cut pivotPair).cut (pivotSingle v)
  chain.read (arithmetic 3) (decoder 3) (fun _ => 0) 0

theorem two_slices_values : (sliceRead 0).1 = 1 ∧ (sliceRead 2).1 = 0 := by decide +kernel

theorem two_slices_work_varies : (sliceRead 0).2 ≠ (sliceRead 2).2 := by decide +kernel

end ZhukCSP.PolyExamples
