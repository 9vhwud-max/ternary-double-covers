import Ternary.LinnetLift

/-! Integral layer certificates in dimensions 12 through 15. -/
namespace Ternary.Linnet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

set_option maxHeartbeats 28000000

def cert12 : Quote 12 :=
  (((Quote.start (b := 270) (fun _ => lower8) 6287049).lift.lift.lift.charge
    [0,0,0,0,283,0,0,0,0,2626]).lift.charge
    [0,0,0,0,0,1545,4532,4102,6694,0,58792])

theorem lower12 {L : List (Box 12)} (h : Double L) : 3332 ≤ L.length :=
  cert12.certify 167914752 651979151064 (by decide +kernel) (by decide +kernel) h

def cert13 : Quote 13 :=
  ((((Quote.start (b := 270) (fun _ => lower8) 1797095).lift.lift.lift.charge
    [0,0,0,0,107,0,0,0,0,0,3427]).lift.charge
    [0,0,0,0,0,590,0,0,0,0,0,179260]).lift.charge
    [0,0,0,0,0,0,14177,9959,27429,14782])

theorem lower13 {L : List (Box 13)} (h : Double L) : 6303 ≤ L.length :=
  cert13.certify 694791644 4327561597568 (by decide +kernel) (by decide +kernel) h

def cert14 : Quote 14 :=
  (((((Quote.start (b := 270) (fun _ => lower8) 1647316).lift.lift.lift.charge
    [0,0,0,0,77]).lift.charge
    [0,0,0,0,0,1243,0,0,0,0,0,74849,2728117]).lift.charge
    [0,0,0,0,0,0,8291]).lift.charge
    [0,0,0,0,0,0,0,195990,70114,450082])

theorem lower14 {L : List (Box 14)} (h : Double L) : 11957 ≤ L.length :=
  cert14.certify 11838896864 91160212522112 (by decide +kernel) (by decide +kernel) h

def cert15 : Quote 15 :=
  ((((((Quote.start (b := 270) (fun _ => lower8) 6994730).lift.lift.lift.charge
    [0,0,0,0,198]).lift.charge
    [0,0,0,0,0,9189]).lift.charge
    [0,0,0,0,0,0,0,0,0,0,0,0,19302398]).lift.charge
    [0,0,0,0,0,0,0,1583531]).lift.charge
    [0,0,0,0,0,0,0,0,0,19815251,7209131,19155723])

theorem lower15 {L : List (Box 15)} (h : Double L) : 22766 ≤ L.length :=
  cert15.certify 902247317860 9547362438911360 (by decide +kernel) (by decide +kernel) h

end Ternary.Linnet
