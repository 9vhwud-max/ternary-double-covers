import Ternary.GaleTie
namespace Ternary.GaleTie
open Lower Chart DawnMix EmberPattern FlarePick SupportCode
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+3))}

def small (b : Box (d+3)) := if 3*d < 5*pairs (tail b) then 1 else 0
def rare (L : List (Box (d+3))) := total L small

end Ternary.GaleTie
