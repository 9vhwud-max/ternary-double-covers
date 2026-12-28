import Ternary.BarkingowlMain

/-! Natural-number weights for four plane roles and three panel roles. -/
namespace Ternary.Bluebill
open Lower Chart
set_option maxHeartbeats 2920000
set_option maxRecDepth 4096

open Poliolimnas Greylag
/-- Four kinds of plane, three kinds of panel. -/
def start : Nat → Nat → Nat
  | 0,0 => 12380
  | 0,1 => 12380
  | 0,2 => 12097
  | 0,3 => 12097
  | 0,4 => 10159
  | 0,5 => 7187
  | 0,6 => 986
  | 0,7 => 0
  | 0,8 => 0
  | 0,9 => 0
  | 1,0 => 5534
  | 1,1 => 5534
  | 1,2 => 3815
  | 1,3 => 4874
  | 1,4 => 2285
  | 1,5 => 1765
  | 1,6 => 1765
  | 1,7 => 0
  | 1,8 => 1765
  | 1,9 => 0
  | 2,0 => 11547
  | 2,1 => 10794
  | 2,2 => 10794
  | 2,3 => 10794
  | 2,4 => 8798
  | 2,5 => 4452
  | 2,6 => 0
  | 2,7 => 0
  | 2,8 => 0
  | 2,9 => 0
  | 3,0 => 13465
  | 3,1 => 13465
  | 3,2 => 11876
  | 3,3 => 12371
  | 3,4 => 10507
  | 3,5 => 1790
  | 3,6 => 1149
  | 3,7 => 0
  | 3,8 => 0
  | 3,9 => 0
  | _,_ => 0

def slope : Nat → Nat → Nat
  | 0,0 => 0
  | 0,1 => 0
  | 0,2 => 0
  | 0,3 => 0
  | 0,4 => 388
  | 0,5 => 1069
  | 0,6 => 2619
  | 0,7 => 2811
  | 0,8 => 2811
  | 0,9 => 2419
  | 1,0 => 0
  | 1,1 => 0
  | 1,2 => 364
  | 1,3 => 12
  | 1,4 => 624
  | 1,5 => 633
  | 1,6 => 633
  | 1,7 => 1075
  | 1,8 => 633
  | 1,9 => 986
  | 2,0 => 0
  | 2,1 => 100
  | 2,2 => 100
  | 2,3 => 100
  | 2,4 => 554
  | 2,5 => 1565
  | 2,6 => 2643
  | 2,7 => 2538
  | 2,8 => 2259
  | 2,9 => 2259
  | 3,0 => 0
  | 3,1 => 0
  | 3,2 => 384
  | 3,3 => 219
  | 3,4 => 668
  | 3,5 => 2838
  | 3,6 => 3051
  | 3,7 => 3285
  | 3,8 => 3285
  | 3,9 => 2693
  | _,_ => 0

def tax : Nat → Nat → Nat
  | 0,0 => 7749
  | 0,1 => 8278
  | 0,2 => 8543
  | 0,3 => 8543
  | 1,0 => 11346
  | 1,1 => 12508
  | 1,2 => 12476
  | 1,3 => 12383
  | 2,0 => 12758
  | 2,1 => 13358
  | 2,2 => 13523
  | 2,3 => 13468
  | _,_ => 0

def ticket (o k r : Nat) := start o k+(1200+slope o k)*r

def need (w h k : Nat) := (w+max h k+1)/2

theorem ticket_le (o k : Nat) {r s : Nat} (m : r≤s) :
    ticket o k r≤ticket o k s := Nat.add_le_add_left (Nat.mul_le_mul_left _ m) _

theorem need_le (w h k r : Nat) (a : w+h≤2*r) (b : w+k≤2*r) :
    need w h k≤r := by unfold need;omega

end Ternary.Bluebill
