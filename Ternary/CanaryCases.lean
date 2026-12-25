import Ternary.CanaryPool

/-! The heavy-point leaders. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price Join bound totalOK rest)
open Spruce (Rib)
variable {p q x y z : Seat}
set_option maxHeartbeats 95000000

theorem hit5b : group keep key5 1 72=true := by decide +kernel

theorem hit4a0 : frag key4 key4 0 2=true := by decide +kernel

theorem hit4a1 : frag key4 key4 2 3=true := by decide +kernel

theorem hit4a2 : frag key4 key4 5 8=true := by decide +kernel

theorem hit4a : group keep key4 0 1=true := by
  exact single (fuse (fuse hit4a0 hit4a1) hit4a2) rfl (by decide +kernel)

theorem hit4c : group keep key4 2 3=true := by decide +kernel

theorem hit4d : group keep key4 5 68=true := by decide +kernel

end Ternary.Canary
