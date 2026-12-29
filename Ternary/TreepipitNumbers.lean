import Ternary.TreepipitLayer

/-! Exact and nonpoint floors including the strict seven-axis bound. -/
namespace Ternary.Treepipit
open Lower Chart
set_option maxHeartbeats 3610000
set_option maxRecDepth 4096

open Meadowlark Mistletoebird
variable {r : Nat}
def value (r : Nat) := [0,2,5,11,20,37,69,129,241][r]?.getD 0

def extra (r : Nat) := [2,1,1,0,1,4,10,19,36][r]?.getD 0

theorem valid (t : r≤8) : StarFloor r (value r) := by
  match r with
  | 0 => exact fun _ _ => Nat.zero_le _
  | 1 => exact fun _ => Meadowlark.one
  | 2 => exact fun _ => Meadowlark.two
  | 3 => exact fun _ => Copperbird.three
  | 4 => exact fun _ => four
  | 5 => exact fun _ => five
  | 6 => exact fun _ => six
  | 7 => exact fun _ => seven
  | 8 => exact fun _ => eight
  | _+9 => omega

theorem full (t : r≤8) : ExactFloor r (value r+extra r) := by
  match r with
  | 0 => exact fun _ p => Goosander.zero _ (Browncreeper.of_double p)
  | 1 => exact fun _ p => Goosander.one (Browncreeper.of_double p)
  | 2 => exact fun _ p => Goosander.two (Browncreeper.of_double p)
  | 3 => exact fun _ p => Goosander.three (Browncreeper.of_double p)
  | 4 => exact fun _ p => Goosander.four (Browncreeper.of_double p)
  | 5 => exact Ternary.five_exact.2
  | 6 => exact fun _ => Galah.lower6
  | 7 => exact Thrush.seven_exact
  | 8 => exact Stork.eight_exact
  | _+9 => omega

theorem gap (s : 2≤r) (t : r≤7) : 2^r+1≤value r := by
  have h : ∀ i : Fin 8, 2≤i.val → 2^i.val+1≤value i.val := by decide +kernel
  exact h ⟨r,by omega⟩ s

theorem rate (s : 2≤r) (t : r≤7) : 129*2^r≤128*value r := by
  have a := gap s t
  have b := Nat.pow_le_pow_right (n:=2) (by decide) t
  omega

end Ternary.Treepipit
