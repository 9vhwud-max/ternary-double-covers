import Ternary.BalanceFloorSample

/-! The two Boolean integrations compute one projected cost. -/
namespace Ternary.BalanceCharge
open Cycle Lift
set_option maxHeartbeats 8160000
set_option maxRecDepth 8166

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
open BalanceWeight (mix Outside faces)
open BalanceFloor (chosen)
def projected (W : Atlas d) (g : Tables d) (E : Bits d) (e : Colors d) : Tables d :=
  fun s y => g s (erase (chosen E e (W s)) y)

theorem charge (W : Atlas d) (g : Tables d) (E : Bits d) (e : Colors d) :
    area (fun x => bill (faces W g E (sample e x)))=2^d*bill (projected W g E e) := by
  let a : Tables d := fun s x => area (faces W g E (sample e x) s)
  have q : (fun x => bill (faces W g E (sample e x)))=
      (fun x => sum6 (fun s => a s x)) := rfl
  rw [q,area6,bill,bill,←sum_mul]
  apply congrArg sum6
  funext s
  exact BalanceFloor.price E e (W s) (g s)

end Ternary.BalanceCharge
