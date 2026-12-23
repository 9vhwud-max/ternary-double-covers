import Ternary.LarchPanel3

/-! Joint compatibility for the indicated rank-two templates; earlier cuts have width at least 67. -/
namespace Ternary.Larch
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 16000
set_option maxHeartbeats 120000000

private theorem q4i3 : Forbid (0,0,3,0,4,0,0,0,0,3) 3 [] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q4i4 : Forbid (0,0,3,0,4,0,0,0,0,3) 4 [3] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q4i1s0 : run10 (0,0,3,0,4,0,0,0,0,3) 1 [3,2] 3 0 = false := by decide +kernel
private theorem q4i1s1 : run10 (0,0,3,0,4,0,0,0,0,3) 1 [3,2] 3 1 = false := by decide +kernel
private theorem q4i1s2 : run10 (0,0,3,0,4,0,0,0,0,3) 1 [3,2] 3 2 = false := by decide +kernel

private theorem q4i1 : Forbid (0,0,3,0,4,0,0,0,0,3) 1 [3,2] := by
  refine ⟨3,by decide,fun k h => ?_⟩
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · exact q4i1s0
  · exact q4i1s1
  · exact q4i1s2

private theorem q4i2s0 : run10 (0,0,3,0,4,0,0,0,0,3) 2 [1,3,2] 2 0 = false := by decide +kernel
private theorem q4i2s1 : run10 (0,0,3,0,4,0,0,0,0,3) 2 [1,3,2] 2 1 = false := by decide +kernel

private theorem q4i2 : Forbid (0,0,3,0,4,0,0,0,0,3) 2 [1,3,2] := by
  refine ⟨2,by decide,fun k h => ?_⟩
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact q4i2s0
  · exact q4i2s1

private theorem q4i0s0 : run10 (0,0,3,0,4,0,0,0,0,3) 0 [1,0,3,2] 2 0 = false := by decide +kernel
private theorem q4i0s1 : run10 (0,0,3,0,4,0,0,0,0,3) 0 [1,0,3,2] 2 1 = false := by decide +kernel

private theorem q4i0 : Forbid (0,0,3,0,4,0,0,0,0,3) 0 [1,0,3,2] := by
  refine ⟨2,by decide,fun k h => ?_⟩
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact q4i0s0
  · exact q4i0s1

theorem block4 : Forbidden (0,0,3,0,4,0,0,0,0,3) := by
  refine ⟨[3,4,1,2,0],by decide +kernel,?_⟩
  exact ⟨q4i3,q4i4,q4i1,q4i2,q4i0,True.intro⟩

private theorem q5i2 : Forbid (0,0,3,0,4,0,0,3,0,0) 2 [] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q5i4 : Forbid (0,0,3,0,4,0,0,3,0,0) 4 [2] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q5i1 : Forbid (0,0,3,0,4,0,0,3,0,0) 1 [3,1] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q5i3 : Forbid (0,0,3,0,4,0,0,3,0,0) 3 [1,3,2] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q5i0s0 : run10 (0,0,3,0,4,0,0,3,0,0) 0 [2,0,3,1] 6 0 = false := by decide +kernel
private theorem q5i0s1 : run10 (0,0,3,0,4,0,0,3,0,0) 0 [2,0,3,1] 6 1 = false := by decide +kernel
private theorem q5i0s2 : run10 (0,0,3,0,4,0,0,3,0,0) 0 [2,0,3,1] 6 2 = false := by decide +kernel
private theorem q5i0s3 : run10 (0,0,3,0,4,0,0,3,0,0) 0 [2,0,3,1] 6 3 = false := by decide +kernel
private theorem q5i0s4 : run10 (0,0,3,0,4,0,0,3,0,0) 0 [2,0,3,1] 6 4 = false := by decide +kernel
private theorem q5i0s5 : run10 (0,0,3,0,4,0,0,3,0,0) 0 [2,0,3,1] 6 5 = false := by decide +kernel

private theorem q5i0 : Forbid (0,0,3,0,4,0,0,3,0,0) 0 [2,0,3,1] := by
  refine ⟨6,by decide,fun k h => ?_⟩
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact q5i0s0
  · exact q5i0s1
  · exact q5i0s2
  · exact q5i0s3
  · exact q5i0s4
  · exact q5i0s5

theorem block5 : Forbidden (0,0,3,0,4,0,0,3,0,0) := by
  refine ⟨[2,4,1,3,0],by decide +kernel,?_⟩
  exact ⟨q5i2,q5i4,q5i1,q5i3,q5i0,True.intro⟩

end Ternary.Larch
