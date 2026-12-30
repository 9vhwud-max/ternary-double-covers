import Ternary.ChattybirdLift

/-! Matching each new floor with the existing exact floor. -/
namespace Ternary.Chattybird
open Lower Chart
set_option maxHeartbeats 5650000
set_option maxRecDepth 5656

open Meadowlark Mistletoebird
variable {d r : Nat}

def base (r : Nat) := [0,2,5,11,21,39,72,133,247][r]?.getD 0

def bonus (r : Nat) := [2,1,1,0,0,2,7,15,30][r]?.getD 0

theorem valid (t : r≤8) : StarFloor r (base r) := by
  match r with
  | 0 => exact fun _ _ => Nat.zero_le _
  | 1 => exact fun _ => Meadowlark.one
  | 2 => exact fun _ => Meadowlark.two
  | 3 => exact fun _ => Copperbird.three
  | 4 => exact fun _ => Slimbill.four
  | 5 => exact fun _ => five
  | 6 => exact fun _ => six
  | 7 => exact fun _ => seven
  | 8 => exact fun _ => eight
  | _+9 => omega

theorem full (t : r≤8) : ExactFloor r (base r+bonus r) := by
  have h : ∀ i : Fin 9, base i.val+bonus i.val=Treepipit.value i.val+Treepipit.extra i.val :=
    by decide +kernel
  rw [show base r+bonus r=_ from h ⟨r,by omega⟩]
  exact Treepipit.full t

theorem ratio (s : 2≤r) (t : r≤7) : 133*2^r≤128*base r := by
  exact (by decide +kernel : ∀ i : Fin 8, 2≤i.val → 133*2^i.val≤128*base i.val)
    ⟨r,by omega⟩ s

end Ternary.Chattybird
