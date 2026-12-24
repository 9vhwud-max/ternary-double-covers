import Ternary.UmberHigh

/-! Additional bounds from the same seven-dimensional price. -/
namespace Ternary.Umber
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill Yarrow Larch
set_option maxHeartbeats 24000000
set_option maxRecDepth 4096

def cert17 : Quote 17 :=
  (((((((Quote.start (b := 145) (fun _ => lower7) 2000000).lift.lift.lift.lift.charge
    [0,0,0,0,1127]).lift.charge
    [0,0,0,0,0,56160]).lift.lift.charge
    [0,0,0,0,0,0,0,9688617]).lift.charge
    [0,0,0,0,0,0,0,0,77183284,0,0,0,0,7373856260]).lift.charge
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15220690154]).lift.charge
    [0,0,0,0,0,0,0,0,0,0,20972620980,0,15452471867])

theorem lower17 {L : List (Box 17)} (h : Double L) : 83060 ≤ L.length :=
  cert17.certify 1214595898936775 31669995961804236800 (by decide +kernel) (by decide +kernel) h

def cert18 : Quote 18 :=
  ((((((Quote.start (b := 145) (fun _ => lower7) 4000000).lift.lift.lift.lift.lift.charge
    [0,0,0,0,0,132721]).lift.lift.charge
    [0,0,0,0,0,0,0,16150487]).lift.charge
    [0,0,0,0,0,0,0,0,260678736]).lift.lift.charge
    [0,0,0,0,0,0,0,0,0,0,43253687327,0,0,0,0,1978252422097]).lift.charge
    [0,0,0,0,0,0,0,0,0,0,0,252887323467,152962604640,1233292604657])

theorem lower18 {L : List (Box 18)} (h : Double L) : 159244 ≤ L.length :=
  cert18.certify 52361856856426728 1694026840574425645056 (by decide +kernel) (by decide +kernel) h

def cert19 : Quote 19 :=
  (((((((Quote.start (b := 145) (fun _ => lower7) 500000).lift.lift.lift.lift.lift.charge
    [0,0,0,0,0,18283]).lift.lift.charge
    [0,0,0,0,0,0,0,2978419]).lift.charge
    [0,0,0,0,0,0,0,0,33973613]).lift.charge
    [0,0,0,0,0,0,0,0,0,128774051]).lift.charge
    [0,0,0,0,0,0,0,0,0,0,9376243008,0,0,0,0,616750275065]).lift.lift.charge
    [0,0,0,0,0,0,0,0,0,0,0,0,1239967474494,531745782105,1420024938770])

theorem lower19 {L : List (Box 19)} (h : Double L) : 306060 ≤ L.length :=
  cert19.certify 128071963139499104 7114300536209559126016 (by decide +kernel) (by decide +kernel) h

def cert20 : Quote 20 :=
  ((((((((Quote.start (b := 145) (fun _ => lower7) 400000).lift.lift.lift.lift.lift.charge
    [0,0,0,0,0,17071]).lift.lift.charge
    [0,0,0,0,0,0,0,3015094]).lift.charge
    [0,0,0,0,0,0,0,0,41299829]).lift.charge
    [0,0,0,0,0,0,0,0,0,85959974]).lift.charge
    [0,0,0,0,0,0,0,0,0,0,12929141546]).lift.lift.charge
    [0,0,0,0,0,0,0,0,0,0,0,0,1554574898867,0,0,0,0,0,583748243522502]).lift.charge
    [0,0,0,0,0,0,0,0,0,0,0,0,0,13426029505111,670088921884,83285256100839])

theorem lower20 {L : List (Box 20)} (h : Double L) : 589178 ≤ L.length :=
  cert20.certify 2042356551509332480 209264145660728773181440 (by decide +kernel) (by decide +kernel) h

end Ternary.Umber
