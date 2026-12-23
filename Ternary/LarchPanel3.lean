import Ternary.LarchPanel2

/-! Joint compatibility for the indicated rank-two templates; earlier cuts have width at least 67. -/
namespace Ternary.Larch
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 16000
set_option maxHeartbeats 120000000

private theorem q3i2 : Forbid (0,0,3,0,3,0,0,4,0,0) 2 [] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q3i3 : Forbid (0,0,3,0,3,0,0,4,0,0) 3 [2] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q3i4 : Forbid (0,0,3,0,3,0,0,4,0,0) 4 [3,2] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q3i0s0 : run10 (0,0,3,0,3,0,0,4,0,0) 0 [3,2,1] 7 0 = false := by decide +kernel
private theorem q3i0s1 : run10 (0,0,3,0,3,0,0,4,0,0) 0 [3,2,1] 7 1 = false := by decide +kernel
private theorem q3i0s2 : run10 (0,0,3,0,3,0,0,4,0,0) 0 [3,2,1] 7 2 = false := by decide +kernel
private theorem q3i0s3 : run10 (0,0,3,0,3,0,0,4,0,0) 0 [3,2,1] 7 3 = false := by decide +kernel
private theorem q3i0s4 : run10 (0,0,3,0,3,0,0,4,0,0) 0 [3,2,1] 7 4 = false := by decide +kernel
private theorem q3i0s5 : run10 (0,0,3,0,3,0,0,4,0,0) 0 [3,2,1] 7 5 = false := by decide +kernel
private theorem q3i0s6 : run10 (0,0,3,0,3,0,0,4,0,0) 0 [3,2,1] 7 6 = false := by decide +kernel

private theorem q3i0 : Forbid (0,0,3,0,3,0,0,4,0,0) 0 [3,2,1] := by
  refine ⟨7,by decide,fun k h => ?_⟩
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact q3i0s0
  · exact q3i0s1
  · exact q3i0s2
  · exact q3i0s3
  · exact q3i0s4
  · exact q3i0s5
  · exact q3i0s6

private theorem q3i1s0 : run10 (0,0,3,0,3,0,0,4,0,0) 1 [0,3,2,1] 7 0 = false := by decide +kernel
private theorem q3i1s1 : run10 (0,0,3,0,3,0,0,4,0,0) 1 [0,3,2,1] 7 1 = false := by decide +kernel
private theorem q3i1s2 : run10 (0,0,3,0,3,0,0,4,0,0) 1 [0,3,2,1] 7 2 = false := by decide +kernel
private theorem q3i1s3 : run10 (0,0,3,0,3,0,0,4,0,0) 1 [0,3,2,1] 7 3 = false := by decide +kernel
private theorem q3i1s4 : run10 (0,0,3,0,3,0,0,4,0,0) 1 [0,3,2,1] 7 4 = false := by decide +kernel
private theorem q3i1s5 : run10 (0,0,3,0,3,0,0,4,0,0) 1 [0,3,2,1] 7 5 = false := by decide +kernel
private theorem q3i1s6 : run10 (0,0,3,0,3,0,0,4,0,0) 1 [0,3,2,1] 7 6 = false := by decide +kernel

private theorem q3i1 : Forbid (0,0,3,0,3,0,0,4,0,0) 1 [0,3,2,1] := by
  refine ⟨7,by decide,fun k h => ?_⟩
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact q3i1s0
  · exact q3i1s1
  · exact q3i1s2
  · exact q3i1s3
  · exact q3i1s4
  · exact q3i1s5
  · exact q3i1s6

theorem block3 : Forbidden (0,0,3,0,3,0,0,4,0,0) := by
  refine ⟨[2,3,4,0,1],by decide +kernel,?_⟩
  exact ⟨q3i2,q3i3,q3i4,q3i0,q3i1,True.intro⟩

end Ternary.Larch
