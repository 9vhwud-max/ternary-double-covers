import Ternary.LarchPanel1

/-! Joint compatibility for the indicated rank-two templates; earlier cuts have width at least 67. -/
namespace Ternary.Larch
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 16000
set_option maxHeartbeats 120000000

private theorem q2i2 : Forbid (0,0,3,0,0,3,0,4,0,0) 2 [] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q2i3 : Forbid (0,0,3,0,0,3,0,4,0,0) 3 [2] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q2i4 : Forbid (0,0,3,0,0,3,0,4,0,0) 4 [3,2] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q2i0s0 : run10 (0,0,3,0,0,3,0,4,0,0) 0 [3,2,1] 6 0 = false := by decide +kernel
private theorem q2i0s1 : run10 (0,0,3,0,0,3,0,4,0,0) 0 [3,2,1] 6 1 = false := by decide +kernel
private theorem q2i0s2 : run10 (0,0,3,0,0,3,0,4,0,0) 0 [3,2,1] 6 2 = false := by decide +kernel
private theorem q2i0s3 : run10 (0,0,3,0,0,3,0,4,0,0) 0 [3,2,1] 6 3 = false := by decide +kernel
private theorem q2i0s4 : run10 (0,0,3,0,0,3,0,4,0,0) 0 [3,2,1] 6 4 = false := by decide +kernel
private theorem q2i0s5 : run10 (0,0,3,0,0,3,0,4,0,0) 0 [3,2,1] 6 5 = false := by decide +kernel

private theorem q2i0 : Forbid (0,0,3,0,0,3,0,4,0,0) 0 [3,2,1] := by
  refine ⟨6,by decide,fun k h => ?_⟩
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact q2i0s0
  · exact q2i0s1
  · exact q2i0s2
  · exact q2i0s3
  · exact q2i0s4
  · exact q2i0s5

private theorem q2i1s0 : run10 (0,0,3,0,0,3,0,4,0,0) 1 [0,3,2,1] 6 0 = false := by decide +kernel
private theorem q2i1s1 : run10 (0,0,3,0,0,3,0,4,0,0) 1 [0,3,2,1] 6 1 = false := by decide +kernel
private theorem q2i1s2 : run10 (0,0,3,0,0,3,0,4,0,0) 1 [0,3,2,1] 6 2 = false := by decide +kernel
private theorem q2i1s3 : run10 (0,0,3,0,0,3,0,4,0,0) 1 [0,3,2,1] 6 3 = false := by decide +kernel
private theorem q2i1s4 : run10 (0,0,3,0,0,3,0,4,0,0) 1 [0,3,2,1] 6 4 = false := by decide +kernel
private theorem q2i1s5 : run10 (0,0,3,0,0,3,0,4,0,0) 1 [0,3,2,1] 6 5 = false := by decide +kernel

private theorem q2i1 : Forbid (0,0,3,0,0,3,0,4,0,0) 1 [0,3,2,1] := by
  refine ⟨6,by decide,fun k h => ?_⟩
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact q2i1s0
  · exact q2i1s1
  · exact q2i1s2
  · exact q2i1s3
  · exact q2i1s4
  · exact q2i1s5

theorem block2 : Forbidden (0,0,3,0,0,3,0,4,0,0) := by
  refine ⟨[2,3,4,0,1],by decide +kernel,?_⟩
  exact ⟨q2i2,q2i3,q2i4,q2i0,q2i1,True.intro⟩

end Ternary.Larch
