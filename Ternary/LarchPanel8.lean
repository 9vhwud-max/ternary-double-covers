import Ternary.LarchPanel6

/-! Joint compatibility for the indicated rank-two templates; earlier cuts have width at least 67. -/
namespace Ternary.Larch
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 16000
set_option maxHeartbeats 120000000

private theorem q8i2 : Forbid (0,0,4,0,4,0,0,2,0,0) 2 [] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q8i3 : Forbid (0,0,4,0,4,0,0,2,0,0) 3 [2] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q8i0 : Forbid (0,0,4,0,4,0,0,2,0,0) 0 [2,1] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q8i1 : Forbid (0,0,4,0,4,0,0,2,0,0) 1 [0,2,1] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q8i4 : Forbid (0,0,4,0,4,0,0,2,0,0) 4 [1,0,3,2] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

theorem block8 : Forbidden (0,0,4,0,4,0,0,2,0,0) := by
  refine ⟨[2,3,0,1,4],by decide +kernel,?_⟩
  exact ⟨q8i2,q8i3,q8i0,q8i1,q8i4,True.intro⟩

private theorem q9i1 : Forbid (0,0,4,0,4,0,1,0,1,0) 1 [] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q9i2 : Forbid (0,0,4,0,4,0,1,0,1,0) 2 [1] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q9i0 : Forbid (0,0,4,0,4,0,1,0,1,0) 0 [1,0] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q9i3 : Forbid (0,0,4,0,4,0,1,0,1,0) 3 [0,2,1] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

private theorem q9i4 : Forbid (0,0,4,0,4,0,1,0,1,0) 4 [3,0,2,1] := by
  refine ⟨1,by decide,fun k h => ?_⟩
  rw [show k=0 by omega]
  decide +kernel

theorem block9 : Forbidden (0,0,4,0,4,0,1,0,1,0) := by
  refine ⟨[1,2,0,3,4],by decide +kernel,?_⟩
  exact ⟨q9i1,q9i2,q9i0,q9i3,q9i4,True.intro⟩

end Ternary.Larch
