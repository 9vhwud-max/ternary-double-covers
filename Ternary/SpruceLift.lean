import Ternary.SprucePrice

/-! Integer layer certificates, recomputed from the new seven-dimensional floor. -/
namespace Ternary.Spruce
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


open Larch
set_option maxHeartbeats 50000000

def cert7 : Quote 7 :=
  (((Quote.start (b := 77) (fun _ => Larch.six_new) 1000000).lift.plus
    (tariff5.lift.lift.scale 27027)).charge
    [0,0,0,0,0,13,36,2])

theorem lower7 {L : List (Box 7)} (h : Double L) : 144 ≤ L.length :=
  cert7.certify 157095 57459404 (by decide +kernel) (by decide +kernel) h

def cert8 : Quote 8 :=
  ((Quote.start (b := 144) (fun _ => lower7) 10000000).lift.charge
    [0,0,0,0,5,5,22,26])

theorem lower8 {L : List (Box 8)} (h : Double L) : 267 ≤ L.length :=
  cert8.certify 156250 130000000 (by decide +kernel) (by decide +kernel) h

def cert9 : Quote 9 :=
  ((Quote.start (b := 144) (fun _ => lower7) 10000000).lift.lift.charge
    [0,0,0,0,56,53,120,387])

theorem lower9 {L : List (Box 9)} (h : Double L) : 498 ≤ L.length :=
  cert9.certify 2343750 1960000000 (by decide +kernel) (by decide +kernel) h

def cert10 : Quote 10 :=
  ((Quote.start (b := 144) (fun _ => lower7) 1000000).lift.lift.lift.charge
    [0,0,0,0,55,45,116,80,597])

theorem lower10 {L : List (Box 10)} (h : Double L) : 932 ≤ L.length :=
  cert10.certify 3000000 3364838400 (by decide +kernel) (by decide +kernel) h

def cert11 : Quote 11 :=
  ((Quote.start (b := 144) (fun _ => lower7) 1000000).lift.lift.lift.lift.charge
    [0,0,0,0,556,351,1178,709,1292,8979])

theorem lower11 {L : List (Box 11)} (h : Double L) : 1754 ≤ L.length :=
  cert11.certify 38250000 64530677760 (by decide +kernel) (by decide +kernel) h

def cert12 : Quote 12 :=
  (((Quote.start (b := 144) (fun _ => lower7) 100000).lift.lift.lift.lift.charge
    [0,0,0,0,74]).lift.charge
    [0,0,0,0,0,336,1085,827,1495,1776,12244])

theorem lower12 {L : List (Box 12)} (h : Double L) : 3311 ≤ L.length :=
  cert12.certify 50625000 137088000000 (by decide +kernel) (by decide +kernel) h

def cert13 : Quote 13 :=
  ((((Quote.start (b := 144) (fun _ => lower7) 10000000).lift.lift.lift.lift.charge
    [0,0,0,0,9444]).lift.charge
    [0,0,0,0,0,43284]).lift.charge
    [0,0,0,0,0,0,1158312,677279,2155534,1011235,1322491,27409992])

theorem lower13 {L : List (Box 13)} (h : Double L) : 6270 ≤ L.length :=
  cert13.certify 70537500000 319334400000000 (by decide +kernel) (by decide +kernel) h

def cert14 : Quote 14 :=
  (((((Quote.start (b := 144) (fun _ => lower7) 1000000).lift.lift.lift.lift.charge
    [0,0,0,0,1167]).lift.charge
    [0,0,0,0,0,5393]).lift.charge
    [0,0,0,0,0,0,166885]).lift.charge
    [0,0,0,0,0,0,0,738978,2166375,1712441,2253745,10470144,18723712])

theorem lower14 {L : List (Box 14)} (h : Double L) : 11902 ≤ L.length :=
  cert14.certify 103950000000 809069604940800 (by decide +kernel) (by decide +kernel) h

def cert15 : Quote 15 :=
  ((((((Quote.start (b := 144) (fun _ => lower7) 10000000).lift.lift.lift.lift.charge
    [0,0,0,0,6645]).lift.charge
    [0,0,0,0,0,158944]).lift.charge
    [0,0,0,0,0,0,374226]).lift.charge
    [0,0,0,0,0,0,0,28948761]).lift.charge
    [0,0,0,0,0,0,0,0,0,436865053,0,670415279,1909590660])

theorem lower15 {L : List (Box 15)} (h : Double L) : 22657 ≤ L.length :=
  cert15.certify 20386512083632 187243708850185216 (by decide +kernel) (by decide +kernel) h

def cert16 : Quote 16 :=
  (((((Quote.start (b := 144) (fun _ => lower7) 1000000).lift.lift.lift.lift.charge
    [0,0,0,0,601]).lift.charge
    [0,0,0,0,0,22039]).lift.lift.charge
    [0,0,0,0,0,0,0,4427903]).lift.lift.charge
    [0,0,0,0,0,0,0,0,0,439335797,196922090,419717412,1866084861,0,4679291951])

theorem lower16 {L : List (Box 16)} (h : Double L) : 43268 ≤ L.length :=
  cert16.certify 34533406287775 523520089453004800 (by decide +kernel) (by decide +kernel) h

end Ternary.Spruce
