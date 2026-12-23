import Ternary.LarchPanel4

/-! Joint compatibility for the indicated rank-two templates; earlier cuts have width at least 67. -/
namespace Ternary.Larch
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 16000
set_option maxHeartbeats 120000000

private theorem q6i3 : Forbid (0,0,4,0,4,0,0,0,0,2) 3 [] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q6i4 : Forbid (0,0,4,0,4,0,0,0,0,2) 4 [3] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q6i0s0 : run10 (0,0,4,0,4,0,0,0,0,2) 0 [3,2] 4 0 = false := by decide +kernel
private theorem q6i0s1 : run10 (0,0,4,0,4,0,0,0,0,2) 0 [3,2] 4 1 = false := by decide +kernel
private theorem q6i0s2 : run10 (0,0,4,0,4,0,0,0,0,2) 0 [3,2] 4 2 = false := by decide +kernel
private theorem q6i0s3 : run10 (0,0,4,0,4,0,0,0,0,2) 0 [3,2] 4 3 = false := by decide +kernel

private theorem q6i0 : Forbid (0,0,4,0,4,0,0,0,0,2) 0 [3,2] := by
  refine ⟨4,by decide,fun k h => ?_⟩
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
  · exact q6i0s0
  · exact q6i0s1
  · exact q6i0s2
  · exact q6i0s3

private theorem q6i1 : Forbid (0,0,4,0,4,0,0,0,0,2) 1 [0,3,2] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q6i2 : Forbid (0,0,4,0,4,0,0,0,0,2) 2 [1,0,3,2] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

theorem block6 : Forbidden (0,0,4,0,4,0,0,0,0,2) := by
  refine ⟨[3,4,0,1,2],by decide +kernel,?_⟩
  exact ⟨q6i3,q6i4,q6i0,q6i1,q6i2,True.intro⟩

private theorem q7i0 : Forbid (0,0,4,0,4,0,0,0,1,1) 0 [] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q7i1 : Forbid (0,0,4,0,4,0,0,0,1,1) 1 [0] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q7i2 : Forbid (0,0,4,0,4,0,0,0,1,1) 2 [1,0] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q7i3 : Forbid (0,0,4,0,4,0,0,0,1,1) 3 [2,1,0] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q7i4 : Forbid (0,0,4,0,4,0,0,0,1,1) 4 [3,2,1,0] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

theorem block7 : Forbidden (0,0,4,0,4,0,0,0,1,1) := by
  refine ⟨[0,1,2,3,4],by decide +kernel,?_⟩
  exact ⟨q7i0,q7i1,q7i2,q7i3,q7i4,True.intro⟩

end Ternary.Larch
