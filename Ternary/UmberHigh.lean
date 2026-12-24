import Ternary.UmberLift

/-! Integral certificates in dimensions thirteen through sixteen. -/
namespace Ternary.Umber
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill Yarrow Larch
set_option maxHeartbeats 24000000
set_option maxRecDepth 4096

def cert13 : Quote 13 :=
  ((((Quote.start (b := 145) (fun _ => lower7) 36000).lift.lift.lift.lift.charge
    [0,0,0,0,34,0,0,0,0,0,793,49338]).lift.charge
    [0,0,0,0,0,156]).lift.charge
    [0,0,0,0,0,0,4170,2438,7760,3640])

theorem lower13 {L : List (Box 13)} (h : Double L) : 6298 ≤ L.length :=
  cert13.certify 253935000 1149768345600 (by decide +kernel) (by decide +kernel) h

def cert14 : Quote 14 :=
  (((((Quote.start (b := 145) (fun _ => lower7) 120000).lift.lift.lift.lift.charge
    [0,0,0,0,140]).lift.charge
    [0,0,0,0,0,647,0,0,0,0,0,209403]).lift.charge
    [0,0,0,0,0,0,20026]).lift.charge
    [0,0,0,0,0,0,0,88677,259965,205493,270449,0,2246845])

theorem lower14 {L : List (Box 14)} (h : Double L) : 11949 ≤ L.length :=
  cert14.certify 12474386950 97076865126400 (by decide +kernel) (by decide +kernel) h

def cert15 : Quote 15 :=
  ((((((Quote.start (b := 145) (fun _ => lower7) 500000).lift.lift.lift.lift.charge
    [0,0,0,0,241]).lift.charge
    [0,0,0,0,0,8998]).lift.charge
    [0,0,0,0,0,0,0,0,0,0,0,0,18411260]).lift.charge
    [0,0,0,0,0,0,0,1514978]).lift.charge
    [0,0,0,0,0,0,0,0,0,18243558,7994938,15684523])

theorem lower15 {L : List (Box 15)} (h : Double L) : 22751 ≤ L.length :=
  cert15.certify 1070565046602 8942572349847552 (by decide +kernel) (by decide +kernel) h

def cert16 : Quote 16 :=
  ((((((Quote.start (b := 145) (fun _ => lower7) 250000).lift.lift.lift.lift.charge
    [0,0,0,0,144]).lift.charge
    [0,0,0,0,0,5562]).lift.lift.charge
    [0,0,0,0,0,0,0,1064121,0,0,0,0,53616679]).lift.charge
    [0,0,0,0,0,0,0,0,1114877,0,0,0,0,0,130209891]).lift.charge
    [0,0,0,0,0,0,0,0,0,87131540,98084077])

theorem lower16 {L : List (Box 16)} (h : Double L) : 43425 ≤ L.length :=
  cert16.certify 8679066374281 130131831895810048 (by decide +kernel) (by decide +kernel) h

end Ternary.Umber
