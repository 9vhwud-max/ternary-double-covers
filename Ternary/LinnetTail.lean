import Ternary.LinnetHigh

/-! Integral layer certificates in dimensions 19 through 20. -/
namespace Ternary.Linnet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

set_option maxHeartbeats 28000000

def cert19 : Quote 19 :=
  (((((((Quote.start (b := 270) (fun _ => lower8) 1010697).lift.lift.lift.lift.charge
    [0,0,0,0,0,2756]).lift.lift.charge
    [0,0,0,0,0,0,0,506394]).lift.charge
    [0,0,0,0,0,0,0,0,4577353]).lift.charge
    [0,0,0,0,0,0,0,0,0,33231681]).lift.charge
    [0,0,0,0,0,0,0,0,0,0,1390281543]).lift.lift.charge
    [0,0,0,0,0,0,0,0,0,0,0,0,221376676407,0,433700182345,923137513384])

theorem lower19 {L : List (Box 19)} (h : Double L) : 306108 ≤ L.length :=
  cert19.certify 16126403784929093 1138358578585249857536 (by decide +kernel) (by decide +kernel) h

def cert20 : Quote 20 :=
  (((((((((Quote.start (b := 270) (fun _ => lower8) 4451769).lift.lift.lift.lift.charge
    [0,0,0,0,0,14184]).lift.lift.charge
    [0,0,0,0,0,0,0,2830494]).lift.charge
    [0,0,0,0,0,0,0,0,30466977]).lift.charge
    [0,0,0,0,0,0,0,0,0,172680405]).lift.charge
    [0,0,0,0,0,0,0,0,0,0,10366028250]).lift.charge
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,43874948003001]).lift.charge
    [0,0,0,0,0,0,0,0,0,0,0,0,1631635925038]).lift.charge
    [0,0,0,0,0,0,0,0,0,0,0,0,0,4164766767576,19307651203110,43056952983983])

theorem lower20 {L : List (Box 20)} (h : Double L) : 589196 ≤ L.length :=
  cert20.certify 1422702660904399706 183655981619001805278304 (by decide +kernel) (by decide +kernel) h

end Ternary.Linnet
