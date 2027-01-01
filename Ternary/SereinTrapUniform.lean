import Ternary.SereinGoodTail

/-! A common lower bound with eleven explicit factors. -/
namespace Ternary.SereinTrap
open Cycle Lift
set_option maxHeartbeats 11460000
set_option maxRecDepth 11466

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
open SereinForm (V base plus form)
variable {α β : Type}
open SereinAngle (bit agree yes no)
variable {U : G k → V d} {v : V d}
open SereinEntry (Linear Free Iso Orth Frame)
variable {P : V d → G n}
open SereinTail (Probe Good)
open SereinClean (Family Valid rating)
open SereinTable (rows)
open SereinDrop (projected)
open SereinOrth (prod)
open SereinBalance (gain room)
theorem safe (m : Nat) : SereinGood.Safe 3145668 10000000 (11+m) := by
  induction m with
  | zero => unfold SereinGood.Safe; decide
  | succ m ih => exact SereinGood.carry ih

theorem uniform (n : Nat) :
    3145668*prod room n≤10000000*prod gain n := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | 10 => decide
  | m+11 => rw [Nat.add_comm m 11]; exact SereinGood.weaken (safe m)

end Ternary.SereinTrap
