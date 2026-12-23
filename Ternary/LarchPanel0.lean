import Ternary.LarchOrder

/-! Joint compatibility for the indicated rank-two templates; earlier cuts have width at least 67. -/
namespace Ternary.Larch
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 16000
set_option maxHeartbeats 120000000

private theorem q0i4 : Forbid (0,0,0,3,0,0,3,4,0,0) 4 [] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q0i0s0 : run10 (0,0,0,3,0,0,3,4,0,0) 0 [3] 4 0 = false := by decide +kernel
private theorem q0i0s1 : run10 (0,0,0,3,0,0,3,4,0,0) 0 [3] 4 1 = false := by decide +kernel
private theorem q0i0s2 : run10 (0,0,0,3,0,0,3,4,0,0) 0 [3] 4 2 = false := by decide +kernel
private theorem q0i0s3 : run10 (0,0,0,3,0,0,3,4,0,0) 0 [3] 4 3 = false := by decide +kernel

private theorem q0i0 : Forbid (0,0,0,3,0,0,3,4,0,0) 0 [3] := by
  refine ⟨4,by decide,fun k h => ?_⟩
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
  · exact q0i0s0
  · exact q0i0s1
  · exact q0i0s2
  · exact q0i0s3

private theorem q0i1s0 : run10 (0,0,0,3,0,0,3,4,0,0) 1 [0,3] 3 0 = false := by decide +kernel
private theorem q0i1s1 : run10 (0,0,0,3,0,0,3,4,0,0) 1 [0,3] 3 1 = false := by decide +kernel
private theorem q0i1s2 : run10 (0,0,0,3,0,0,3,4,0,0) 1 [0,3] 3 2 = false := by decide +kernel

private theorem q0i1 : Forbid (0,0,0,3,0,0,3,4,0,0) 1 [0,3] := by
  refine ⟨3,by decide,fun k h => ?_⟩
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · exact q0i1s0
  · exact q0i1s1
  · exact q0i1s2

private theorem q0i2 : Forbid (0,0,0,3,0,0,3,4,0,0) 2 [1,0,3] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q0i3 : Forbid (0,0,0,3,0,0,3,4,0,0) 3 [2,1,0,3] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

theorem block0 : Forbidden (0,0,0,3,0,0,3,4,0,0) := by
  refine ⟨[4,0,1,2,3],by decide +kernel,?_⟩
  exact ⟨q0i4,q0i0,q0i1,q0i2,q0i3,True.intro⟩

end Ternary.Larch
