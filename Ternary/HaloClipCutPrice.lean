import Ternary.HaloClipBase
namespace Ternary.HaloClip
open Lower Chart DawnMix EmberPattern FlarePick SupportCode GaleTie
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+3))}

def localGap (A M : List (Box (d+3))) (x : Window d) :=
  45 - (3*min (qty A M x) 9 +
    2*(tax A first second third (tailVol x)+tax M first second third (tailVol x)))

def priceGap (A M : List (Box (d+3))) := census 1 1 (localGap A M)

end Ternary.HaloClip
