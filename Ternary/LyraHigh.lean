import Ternary.LyraMiddle

/-! All-rank certificates in dimensions 20 through 22. -/
namespace Ternary.Lyra
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Larch
set_option maxHeartbeats 50000000

def cert20 : Quote 20 :=
  (charge (Quote.start (b := 145) (fun _ => Umber.lower7) 749239114832).lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
    [0,0,0,0,0,56561,0,48850,50431,0,115652,79904,0,0,1006763])

theorem lower20 {L : List (Box 20)} (h : Double L) : 598833 ≤ L.length :=
  cert20.certify 3827243944571657686422804 391748021618991549117523144704 (by decide +kernel) (by decide +kernel) h

def cert21 : Quote 21 :=
  (charge (charge (Quote.start (b := 145) (fun _ => Umber.lower7) 127095391348).lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,88987,590697]).lift
    [0,0,0,0,0,184484,0,122085,214541,0,147942,534357])

theorem lower21 {L : List (Box 21)} (h : Double L) : 1157704 ≤ L.length :=
  cert21.certify 13449227521534868099836800 2612576494835704865300152320000 (by decide +kernel) (by decide +kernel) h

def cert22 : Quote 22 :=
  (charge (charge (Quote.start (b := 78) (fun _ => Umber.lower6) 1045376610).lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,413651900]).lift.lift
    [0,0,0,0,0,322323,0,267656,110367,453948,0,125287,1415282,0,0,0,7726339])

theorem lower22 {L : List (Box 22)} (h : Double L) : 2240278 ≤ L.length :=
  cert22.certify 33701984632002048553699200 9415569354364711389354157670400 (by decide +kernel) (by decide +kernel) h

end Ternary.Lyra
