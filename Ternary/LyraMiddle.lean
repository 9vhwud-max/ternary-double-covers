import Ternary.LyraLower

/-! All-rank certificates in dimensions 16 through 19. -/
namespace Ternary.Lyra
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Larch
set_option maxHeartbeats 50000000

def cert16 : Quote 16 :=
  (charge (charge (charge (Quote.start (b := 145) (fun _ => Umber.lower7) 815192209854642).lift.lift.lift.lift.lift.lift.lift
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,60707]).lift
    [0,0,0,0,0,0,0,0,0,0,1018]).lift
    [0,0,0,0,357,947,0,1786,465])

theorem lower16 {L : List (Box 16)} (h : Double L) : 43756 ≤ L.length :=
  cert16.certify 27684240930619107917772 434421280186445972174739456 (by decide +kernel) (by decide +kernel) h

def cert17 : Quote 17 :=
  (charge (charge (Quote.start (b := 145) (fun _ => Umber.lower7) 233015212668341).lift.lift.lift.lift.lift.lift.lift.lift.lift
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,297136]).lift
    [0,0,0,0,1116,4253,0,5205,5384,0,5476,28634])

theorem lower17 {L : List (Box 17)} (h : Double L) : 83923 ≤ L.length :=
  cert17.certify 141389571884994334211755 3693697760623699307419903360 (by decide +kernel) (by decide +kernel) h

def cert18 : Quote 18 :=
  (charge (charge (Quote.start (b := 145) (fun _ => Umber.lower7) 15452075693694).lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1137531]).lift
    [0,0,0,0,929,4583,0,4167,6674,0,3163,25148])

theorem lower18 {L : List (Box 18)} (h : Double L) : 161284 ≤ L.length :=
  cert18.certify 173313566561998727296413 7887854153151531323568121344 (by decide +kernel) (by decide +kernel) h

def cert19 : Quote 19 :=
  (charge (Quote.start (b := 145) (fun _ => Umber.lower7) 6705065066296).lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
    [0,0,0,0,0,36410,0,16803,49015,222,57784,0,69794,344216])

theorem lower19 {L : List (Box 19)} (h : Double L) : 310460 ≤ L.length :=
  cert19.certify 1529183463012098939104782 107742321387932134657231276032 (by decide +kernel) (by decide +kernel) h

end Ternary.Lyra
