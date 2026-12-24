import Ternary.LyraQuote

/-! All-rank certificates in dimensions 12 through 15. -/
namespace Ternary.Lyra
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Larch
set_option maxHeartbeats 50000000

def cert12 : Quote 12 :=
  (charge (charge (Quote.start (b := 270) (fun _ => Linnet.lower8) 87520676540998615040).lift.lift
    [0,0,0,0,0,0,0,0,0,188]).lift.lift
    [0,0,0,0,211,151,368,592,122,0,6170])

theorem lower12 {L : List (Box 12)} (h : Double L) : 3334 ≤ L.length :=
  cert12.certify 2340002688709340480427 9072546700694093862884688 (by decide +kernel) (by decide +kernel) h

def cert13 : Quote 13 :=
  (charge (charge (Quote.start (b := 270) (fun _ => Linnet.lower8) 181706941189158338560).lift.lift.lift
    [0,0,0,0,0,0,0,0,0,0,4690,140685]).lift.lift
    [0,0,0,0,5226,3447,8300,9966,16178])

theorem lower13 {L : List (Box 13)} (h : Double L) : 6314 ≤ L.length :=
  cert13.certify 70269133902869931254400 437496798437815495677542400 (by decide +kernel) (by decide +kernel) h

def cert14 : Quote 14 :=
  (charge (charge (Quote.start (b := 270) (fun _ => Linnet.lower8) 2795454102710112256).lift.lift.lift.lift
    [0,0,0,0,0,0,0,0,0,0,0,2097,41797]).lift.lift
    [0,0,0,0,1027,571,1769,685,4511,442])

theorem lower14 {L : List (Box 14)} (h : Double L) : 12000 ≤ L.length :=
  cert14.certify 16344695559493456073856 170042125838904622561886208 (by decide +kernel) (by decide +kernel) h

def cert15 : Quote 15 :=
  (charge (charge (Quote.start (b := 270) (fun _ => Linnet.lower8) 150455808971792000).lift.lift.lift.lift.lift
    [0,0,0,0,0,0,0,0,0,0,0,0,0,62722]).lift.lift
    [0,0,0,0,153,1018,0,1466,575,2805])

theorem lower15 {L : List (Box 15)} (h : Double L) : 22873 ≤ L.length :=
  cert15.certify 20198948826651107679000 198876886969697891500032000 (by decide +kernel) (by decide +kernel) h

end Ternary.Lyra
