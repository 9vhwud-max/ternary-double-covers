import Ternary.GaleTie
namespace Ternary.HaloClip
open Lower Chart DawnMix EmberPattern FlarePick SupportCode
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+3))}

def small (b : Box (d+3)) := if 17*d < 29*pairs (tail b) then 1 else 0
def rare (L : List (Box (d+3))) := total L small

end Ternary.HaloClip
