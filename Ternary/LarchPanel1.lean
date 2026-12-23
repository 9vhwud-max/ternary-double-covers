import Ternary.LarchPanel0

/-! Joint compatibility for the indicated rank-two templates; earlier cuts have width at least 67. -/
namespace Ternary.Larch
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 16000
set_option maxHeartbeats 120000000

private theorem q1i3 : Forbid (0,0,0,3,0,3,0,4,0,0) 3 [] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q1i2 : Forbid (0,0,0,3,0,3,0,4,0,0) 2 [2] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q1i4 : Forbid (0,0,0,3,0,3,0,4,0,0) 4 [2,3] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q1i1s0 : run10 (0,0,0,3,0,3,0,4,0,0) 1 [3,1,2] 6 0 = false := by decide +kernel
private theorem q1i1s1 : run10 (0,0,0,3,0,3,0,4,0,0) 1 [3,1,2] 6 1 = false := by decide +kernel
private theorem q1i1s2 : run10 (0,0,0,3,0,3,0,4,0,0) 1 [3,1,2] 6 2 = false := by decide +kernel
private theorem q1i1s3 : run10 (0,0,0,3,0,3,0,4,0,0) 1 [3,1,2] 6 3 = false := by decide +kernel
private theorem q1i1s4 : run10 (0,0,0,3,0,3,0,4,0,0) 1 [3,1,2] 6 4 = false := by decide +kernel
private theorem q1i1s5 : run10 (0,0,0,3,0,3,0,4,0,0) 1 [3,1,2] 6 5 = false := by decide +kernel

private theorem q1i1 : Forbid (0,0,0,3,0,3,0,4,0,0) 1 [3,1,2] := by
  refine ⟨6,by decide,fun k h => ?_⟩
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact q1i1s0
  · exact q1i1s1
  · exact q1i1s2
  · exact q1i1s3
  · exact q1i1s4
  · exact q1i1s5

private theorem q1i0s0 : run10 (0,0,0,3,0,3,0,4,0,0) 0 [0,3,1,2] 4 0 = false := by decide +kernel
private theorem q1i0s1 : run10 (0,0,0,3,0,3,0,4,0,0) 0 [0,3,1,2] 4 1 = false := by decide +kernel
private theorem q1i0s2 : run10 (0,0,0,3,0,3,0,4,0,0) 0 [0,3,1,2] 4 2 = false := by decide +kernel
private theorem q1i0s3 : run10 (0,0,0,3,0,3,0,4,0,0) 0 [0,3,1,2] 4 3 = false := by decide +kernel

private theorem q1i0 : Forbid (0,0,0,3,0,3,0,4,0,0) 0 [0,3,1,2] := by
  refine ⟨4,by decide,fun k h => ?_⟩
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
  · exact q1i0s0
  · exact q1i0s1
  · exact q1i0s2
  · exact q1i0s3

theorem block1 : Forbidden (0,0,0,3,0,3,0,4,0,0) := by
  refine ⟨[3,2,4,1,0],by decide +kernel,?_⟩
  exact ⟨q1i3,q1i2,q1i4,q1i1,q1i0,True.intro⟩

end Ternary.Larch
