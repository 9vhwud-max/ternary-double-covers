import Ternary.LyraHigh

/-! All-rank certificates in dimensions 23 through 25. -/
namespace Ternary.Lyra
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Larch
set_option maxHeartbeats 50000000

def cert23 : Quote 23 :=
  (charge (charge (Quote.start (b := 78) (fun _ => Umber.lower6) 215917712).lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9355248609]).lift.lift
    [0,0,0,0,0,1338518,0,1182963,521185,932853,2007397,0,0,8541943,0,0,0,8246861])

theorem lower23 {L : List (Box 23)} (h : Double L) : 4339927 ≤ L.length :=
  cert23.certify 159515980229978089677466839 83188127292447611608917775524864 (by decide +kernel) (by decide +kernel) h

def cert24 : Quote 24 :=
  (charge (charge (Quote.start (b := 78) (fun _ => Umber.lower6) 3935519).lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
    [0,0,0,0,0,0,0,0,0,0,0,88679,0,0,295554]).lift
    [0,0,0,0,0,551866,0,318789,581128,0,422465,0,0,0,0,745977,0,0,30080947])

theorem lower24 {L : List (Box 24)} (h : Double L) : 8419976 ≤ L.length :=
  cert24.certify 68891548573832113274745600 69215548532872734850706885836800 (by decide +kernel) (by decide +kernel) h

def cert25 : Quote 25 :=
  (charge (charge (Quote.start (b := 78) (fun _ => Umber.lower6) 574949).lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3019298]).lift
    [0,0,0,0,0,1431304,700384,0,2376685,471538,0,3643510,1699053,0,0,15361923,0,0,0,0,0,0,0,61216564228])

theorem lower25 {L : List (Box 25)} (h : Double L) : 16354371 ≤ L.length :=
  cert25.certify 257070530831176648302758137 446799726876115961658719288221696 (by decide +kernel) (by decide +kernel) h

end Ternary.Lyra
