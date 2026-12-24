import Ternary.UmberSix

/-! New unconditional bounds, starting from dimension six. -/
namespace Ternary.Umber
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill Yarrow Larch
set_option maxHeartbeats 24000000
set_option maxRecDepth 4096

def baseFee (k : Nat) := [13,10,6,2,0,0].getD k 0

def basic5 : Quote 5 :=
  ⟨baseFee,110,fun L h => by
    rw [sum5]
    change 110 ≤ 13*C L 0+10*C L 1+6*C L 2+2*C L 3+0*C L 4+0*C L 5
    simpa using Spruce.basic h⟩

def cert7 : Quote 7 :=
  (((Quote.start (b := 78) (fun _ => lower6) 7200000).plus (basic5.lift.scale 22500)).lift.charge
    [0,0,0,0,1,14,41,9])

theorem lower7 {L : List (Box 7)} (h : Double L) : 145 ≤ L.length :=
  cert7.certify 112500 86443200 (by decide +kernel) (by decide +kernel) h

def cert8 : Quote 8 :=
  ((Quote.start (b := 145) (fun _ => lower7) 2000000).lift.charge
    [0,0,0,0,1,1,4,5])

theorem lower8 {L : List (Box 8)} (h : Double L) : 269 ≤ L.length :=
  cert8.certify 31250 26000000 (by decide +kernel) (by decide +kernel) h

def cert9 : Quote 9 :=
  ((Quote.start (b := 145) (fun _ => lower7) 360000).lift.lift.charge
    [0,0,0,0,2,2,4,14])

theorem lower9 {L : List (Box 9)} (h : Double L) : 501 ≤ L.length :=
  cert9.certify 84375 70560000 (by decide +kernel) (by decide +kernel) h

def cert10 : Quote 10 :=
  ((Quote.start (b := 145) (fun _ => lower7) 200000).lift.lift.lift.charge
    [0,0,0,0,11,9,23,16,119])

theorem lower10 {L : List (Box 10)} (h : Double L) : 938 ≤ L.length :=
  cert10.certify 600000 672656640 (by decide +kernel) (by decide +kernel) h

def cert11 : Quote 11 :=
  ((Quote.start (b := 145) (fun _ => lower7) 300000).lift.lift.lift.lift.charge
    [0,0,0,0,167,105,353,213,388,2694])

theorem lower11 {L : List (Box 11)} (h : Double L) : 1764 ≤ L.length :=
  cert11.certify 11475000 19360723200 (by decide +kernel) (by decide +kernel) h

def cert12 : Quote 12 :=
  (((Quote.start (b := 145) (fun _ => lower7) 50000).lift.lift.lift.lift.charge
    [0,0,0,0,37,0,0,0,0,296]).lift.charge
    [0,0,0,0,0,168,543,413,748,0,6122])

theorem lower12 {L : List (Box 12)} (h : Double L) : 3328 ≤ L.length :=
  cert12.certify 25312500 68544000000 (by decide +kernel) (by decide +kernel) h

end Ternary.Umber
