import Ternary.TagExampleRows

/-! Checking the cover equations in four dimensions. -/
namespace Ternary.TagExample
open Cycle Lift
set_option maxHeartbeats 7710000
set_option maxRecDepth 7716

open Rustywing (Hue)
open Waterjay (coord MatrixAt)
open Amberwing (tag)
open Snowjay (word)
open Marshjay (Colors)
open Bronzejay (Six Atlas)
open Stonjay (projection)
open Woodjay (Bias tilt tilt_mass)
open Dawnfinch (total)
open Grayjay (point)
open Copperjay (rowMass BalancedPair Criterion)
variable {d : Nat}
open TagComparison (SquarePlus)
open Pinejay (Connected)
open Dawnfinch (dot sign)
open TagTrial (Both)

set_option maxHeartbeats 18000000 in
theorem count : ∀ a b c e : Hue, tally boxes (a,b,c,e,())=2 := by
  decide +kernel

theorem cover : Double boxes := by
  rintro ⟨a,b,c,e,u⟩
  cases u
  exact count a b c e

theorem certificate : 2^4<boxes.length :=
  Bronzejay.strict inside balanced cover

end Ternary.TagExample
