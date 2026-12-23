import Ternary.LarchPanel8

/-! Joint compatibility for the indicated rank-two templates; earlier cuts have width at least 67. -/
namespace Ternary.Larch
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 16000
set_option maxHeartbeats 120000000

private theorem q10i1 : Forbid (0,0,4,0,6,0,0,0,0,0) 1 [] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q10i2 : Forbid (0,0,4,0,6,0,0,0,0,0) 2 [1] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q10i4 : Forbid (0,0,4,0,6,0,0,0,0,0) 4 [2,1] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q10i0 : Forbid (0,0,4,0,6,0,0,0,0,0) 0 [3,1,0] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q10i3 : Forbid (0,0,4,0,6,0,0,0,0,0) 3 [0,3,2,1] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

theorem block10 : Forbidden (0,0,4,0,6,0,0,0,0,0) := by
  refine ⟨[1,2,4,0,3],by decide +kernel,?_⟩
  exact ⟨q10i1,q10i2,q10i4,q10i0,q10i3,True.intro⟩

private theorem q11i0 : Forbid (0,0,5,0,5,0,0,0,0,0) 0 [] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q11i1 : Forbid (0,0,5,0,5,0,0,0,0,0) 1 [0] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q11i2 : Forbid (0,0,5,0,5,0,0,0,0,0) 2 [1,0] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q11i3 : Forbid (0,0,5,0,5,0,0,0,0,0) 3 [2,1,0] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q11i4 : Forbid (0,0,5,0,5,0,0,0,0,0) 4 [3,2,1,0] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

theorem block11 : Forbidden (0,0,5,0,5,0,0,0,0,0) := by
  refine ⟨[0,1,2,3,4],by decide +kernel,?_⟩
  exact ⟨q11i0,q11i1,q11i2,q11i3,q11i4,True.intro⟩

end Ternary.Larch
