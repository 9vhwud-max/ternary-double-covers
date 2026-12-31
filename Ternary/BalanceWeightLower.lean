import Ternary.BalanceWeightFreeze

/-! Apply three halves on every fixed exterior assignment without changing dimension. -/
namespace Ternary.BalanceWeight
open Cycle Lift
set_option maxHeartbeats 8140000
set_option maxRecDepth 8146

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open Bronzejay (Twice Balanced)
open Fernjay (erase mirror)
theorem preserved {W : Atlas d} {g : Tables d} (c : Exact W g)
    (E : Bits d) (x : Colors d) :
    Exact (freeze W E) (faces W g E x) := by
  intro z
  simp only [faces,aligned]
  exact c _

theorem fixed_cost {W : Atlas d} {g : Tables d} {E : Bits d}
    (c : Exact W g) (v : Outside W E) (x : Colors d) :
    3*2^d≤2*bill (faces W g E x) :=
  BalanceLock.sharp (preserved c E x) (balanced v)

end Ternary.BalanceWeight
