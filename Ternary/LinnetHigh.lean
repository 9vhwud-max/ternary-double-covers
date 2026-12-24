import Ternary.LinnetRange

/-! Integral layer certificates in dimensions 16 through 18. -/
namespace Ternary.Linnet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

set_option maxHeartbeats 28000000

def cert16 : Quote 16 :=
  ((((((Quote.start (b := 270) (fun _ => lower8) 78457448).lift.lift.lift.charge
    [0,0,0,0,2043]).lift.charge
    [0,0,0,0,0,134125]).lift.lift.charge
    [0,0,0,0,0,0,0,20327221,0,0,0,0,0,3357639395]).lift.charge
    [0,0,0,0,0,0,0,0,132246895]).lift.charge
    [0,0,0,0,0,0,0,0,45769040,301727092,4399906273,0,6162592030])

theorem lower16 {L : List (Box 16)} (h : Double L) : 43448 ≤ L.length :=
  cert16.certify 170632420861242 3023605129663911936 (by decide +kernel) (by decide +kernel) h

def cert17 : Quote 17 :=
  (((((((Quote.start (b := 270) (fun _ => lower8) 42170713).lift.lift.lift.charge
    [0,0,0,0,688]).lift.charge
    [0,0,0,0,0,92610]).lift.lift.charge
    [0,0,0,0,0,0,0,12288615]).lift.charge
    [0,0,0,0,0,0,0,0,149116764]).lift.charge
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,325114703988]).lift.charge
    [0,0,0,0,0,0,0,0,0,0,28089803224,0,53907578681,44062876822])

theorem lower17 {L : List (Box 17)} (h : Double L) : 83097 ≤ L.length :=
  cert17.certify 1647880926823188 48240356249237102424 (by decide +kernel) (by decide +kernel) h

def cert18 : Quote 18 :=
  (((((((Quote.start (b := 270) (fun _ => lower8) 144937).lift.lift.lift.lift.charge
    [0,0,0,0,0,366]).lift.lift.charge
    [0,0,0,0,0,0,0,47565]).lift.charge
    [0,0,0,0,0,0,0,0,744455]).lift.charge
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2850576383]).lift.charge
    [0,0,0,0,0,0,0,0,0,0,126190771]).lift.charge
    [0,0,0,0,0,0,0,0,0,0,0,744868601,393418828,3657198424])

theorem lower18 {L : List (Box 18)} (h : Double L) : 159304 ≤ L.length :=
  cert18.certify 115149176064741 4919919472968807552 (by decide +kernel) (by decide +kernel) h

end Ternary.Linnet
