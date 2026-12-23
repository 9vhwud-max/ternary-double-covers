import Ternary.LarchQuote

/-! Retain the five-dimensional fee alongside the new six-dimensional bound before rounding. -/
namespace Ternary.Larch
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxHeartbeats 46000000

def cert7 : Quote 7 :=
  (((Quote.start (b := 77) (fun _ => six_new) 16128000).lift.plus
    (Quote.fifth.lift.lift.scale 12600)).charge
    [0,0,0,0,8,60,190,65])

theorem lower7 {L : List (Box 7)} (h : Double L) : 143 ≤ L.length :=
  cert7.certify 856800 387072000 (by decide +kernel) (by decide +kernel) h

def cert8 : Quote 8 :=
  ((((Quote.start (b := 143) (fun _ => lower7) 87091200).lift.plus
    ((Quote.low18 (d := 8) (by decide)).scale 9844800)).plus
    ((Quote.low23 (d := 8) (by decide)).scale 5980800)).charge
    [0,0,0,0,45,45,189,1])

theorem lower8 {L : List (Box 8)} (h : Double L) : 266 ≤ L.length :=
  cert8.certify 1360800 1132185600 (by decide +kernel) (by decide +kernel) h

def cert9 : Quote 9 :=
  (((Quote.start (b := 266) (fun _ => lower8) 193536000).lift.plus
    ((Quote.low18 (d := 9) (by decide)).scale 10231200)).charge
    [0,0,0,0,42,47,108,367])

theorem lower9 {L : List (Box 9)} (h : Double L) : 496 ≤ L.length :=
  cert9.certify 1512000 2903040000 (by decide +kernel) (by decide +kernel) h

def cert10 : Quote 10 :=
  ((Quote.start (b := 496) (fun _ => lower9) 1000000000).lift.charge
    [0,0,0,0,93,105,264,282,1710])

theorem lower10 {L : List (Box 10)} (h : Double L) : 928 ≤ L.length :=
  cert10.certify 3906250 17000000000 (by decide +kernel) (by decide +kernel) h

def cert11 : Quote 11 :=
  ((Quote.start (b := 266) (fun _ => lower8) 100000000).lift.lift.lift.charge
    [0,0,0,0,3175,2417,7494,5689,9205,63336])

theorem lower11 {L : List (Box 11)} (h : Double L) : 1745 ≤ L.length :=
  cert11.certify 189843750 489614187840 (by decide +kernel) (by decide +kernel) h

def cert12 : Quote 12 :=
  (((Quote.start (b := 143) (fun _ => lower7) 1000000).lift.lift.lift.lift.charge
    [0,0,0,0,741]).lift.charge
    [0,0,0,0,0,3362,10854,8269,14951,17756,122436])

theorem lower12 {L : List (Box 12)} (h : Double L) : 3295 ≤ L.length :=
  cert12.certify 506250000 1371025152000 (by decide +kernel) (by decide +kernel) h

def cert13 : Quote 13 :=
  ((((Quote.start (b := 143) (fun _ => lower7) 1000000).lift.lift.lift.lift.charge
    [0,0,0,0,944]).lift.charge
    [0,0,0,0,0,4328]).lift.charge
    [0,0,0,0,0,0,115831,67728,215553,101124,132249,2740999])

theorem lower13 {L : List (Box 13)} (h : Double L) : 6241 ≤ L.length :=
  cert13.certify 7053750000 31933440000000 (by decide +kernel) (by decide +kernel) h

def cert14 : Quote 14 :=
  (((((Quote.start (b := 143) (fun _ => lower7) 1000000).lift.lift.lift.lift.charge
    [0,0,0,0,1167]).lift.charge
    [0,0,0,0,0,5393]).lift.charge
    [0,0,0,0,0,0,166885]).lift.charge
    [0,0,0,0,0,0,0,738978,2166375,1712441,2253745,10470144,18723712])

theorem lower14 {L : List (Box 14)} (h : Double L) : 11855 ≤ L.length :=
  cert14.certify 103950000000 809069604940800 (by decide +kernel) (by decide +kernel) h

def cert15 : Quote 15 :=
  ((((((Quote.start (b := 143) (fun _ => lower7) 10000000).lift.lift.lift.lift.charge
    [0,0,0,0,14074]).lift.charge
    [0,0,0,0,0,65547]).lift.charge
    [0,0,0,0,0,0,2327867]).lift.charge
    [0,0,0,0,0,0,0,10842059]).lift.charge
    [0,0,0,0,0,0,0,0,257570582,150881478,514275205,405314114,0,9420947946])

theorem lower15 {L : List (Box 15)} (h : Double L) : 22574 ≤ L.length :=
  cert15.certify 16216200000000 221405184000000000 (by decide +kernel) (by decide +kernel) h

def cert16 : Quote 16 :=
  (((((Quote.start (b := 143) (fun _ => lower7) 1000000).lift.lift.lift.lift.charge
    [0,0,0,0,601]).lift.charge
    [0,0,0,0,0,22039]).lift.lift.charge
    [0,0,0,0,0,0,0,4427903]).lift.lift.charge
    [0,0,0,0,0,0,0,0,0,439335797,196922090,419717412,1866084861,0,4679291951])

theorem lower16 {L : List (Box 16)} (h : Double L) : 43112 ≤ L.length :=
  cert16.certify 34533406287775 523520089453004800 (by decide +kernel) (by decide +kernel) h

end Ternary.Larch
