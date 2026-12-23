import Ternary.CedarMatrix

/-! If a blank is a pivot it can be labelled 0. Otherwise all four blanks have positive excess. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem Wren
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 16000
set_option maxHeartbeats 120000000

private theorem blank8_0 : run pairs8 0 [] (eight false) 8 0 = false := by decide +kernel

private theorem blank8_1 : run pairs8 0 [] (eight false) 8 1 = false := by decide +kernel

private theorem blank8_2 : run pairs8 0 [] (eight false) 8 2 = false := by decide +kernel

private theorem blank8_3 : run pairs8 0 [] (eight false) 8 3 = false := by decide +kernel

private theorem blank8_4 : run pairs8 0 [] (eight false) 8 4 = false := by decide +kernel

private theorem blank8_5 : run pairs8 0 [] (eight false) 8 5 = false := by decide +kernel

private theorem blank8_6 : run pairs8 0 [] (eight false) 8 6 = false := by decide +kernel

private theorem blank8_7 : run pairs8 0 [] (eight false) 8 7 = false := by decide +kernel

theorem blank8 : Blocked pairs8 0 [] (eight false) := by
  refine ⟨8,by decide,fun k h => ?_⟩
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact blank8_0
  · exact blank8_1
  · exact blank8_2
  · exact blank8_3
  · exact blank8_4
  · exact blank8_5
  · exact blank8_6
  · exact blank8_7

private theorem centre8_0 : run pairs8 4 [0,1,2,3] (eight true) 4 0 = false := by decide +kernel

private theorem centre8_1 : run pairs8 4 [0,1,2,3] (eight true) 4 1 = false := by decide +kernel

private theorem centre8_2 : run pairs8 4 [0,1,2,3] (eight true) 4 2 = false := by decide +kernel

private theorem centre8_3 : run pairs8 4 [0,1,2,3] (eight true) 4 3 = false := by decide +kernel

theorem centre8 : Blocked pairs8 4 [0,1,2,3] (eight true) := by
  refine ⟨4,by decide,fun k h => ?_⟩
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
  · exact centre8_0
  · exact centre8_1
  · exact centre8_2
  · exact centre8_3

end Ternary.Cedar
