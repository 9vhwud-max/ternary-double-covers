import Ternary.LinnetSharp

/-! New unconditional bounds from dimension eight, with exact natural-number multipliers. -/
namespace Ternary.Linnet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

set_option maxHeartbeats 25000000

def cert8 : Quote 8 :=
  ((((Quote.start (b := 145) (fun _ => Umber.lower7) 941780729).plus (base.scale 61314).lift.lift).charge
    [0,0,0,0,0,193]).lift.charge
    [0,0,0,0,243,73,2015,3482])

theorem lower8 {L : List (Box 8)} (h : Double L) : 270 ≤ L.length :=
  cert8.certify 7366968 13184335781 (by decide +kernel) (by decide +kernel) h

def cert9 : Quote 9 :=
  ((((Quote.start (b := 270) (fun _ => lower8) 27099952).plus (base.scale 126).lift.lift.lift).charge
    [0,0,0,0,0,0,0,18]).lift.charge
    [0,0,0,0,3,9,16,19,30])

theorem lower9 {L : List (Box 9)} (h : Double L) : 503 ≤ L.length :=
  cert9.certify 114666 432469516 (by decide +kernel) (by decide +kernel) h

def cert10 : Quote 10 :=
  (((Quote.start (b := 503) (fun _ => lower9) 24414371).charge
    [0,0,0,0,0,0,0,2]).lift.charge
    [0,0,0,0,2,3,6,0,42])

theorem lower10 {L : List (Box 10)} (h : Double L) : 940 ≤ L.length :=
  cert10.certify 102826 413135222 (by decide +kernel) (by decide +kernel) h

def cert11 : Quote 11 :=
  (((Quote.start (b := 270) (fun _ => lower8) 8598363).lift.charge
    [0,0,0,0,0,0,0,0,132]).lift.lift.charge
    [0,0,0,0,273,208,644,489,0,5446])

theorem lower11 {L : List (Box 11)} (h : Double L) : 1767 ≤ L.length :=
  cert11.certify 16320633 42100474908 (by decide +kernel) (by decide +kernel) h

end Ternary.Linnet
