import Ternary.MaskProbePaired

/-! Sum over all axes by binary translation. -/
namespace Ternary.MaskProbe
open Cycle Lift
set_option maxHeartbeats 9040000
set_option maxRecDepth 9046

open Marshjay
open Larkjay (put same)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSource (mask)
open MaskPower (Wide)
variable {d : Nat}
open MaskWeight (gather)
open MaskShare (contact test flip edge turn still twice fixed)
open MaskFlow (base apex only)
open MaskQuery (spans stays crosses)
noncomputable def invoice (L : List (Box d)) (e : Colors d) (b : Box d) :=
  area (fun y => gather (List.finRange d) (fun i => debt L e y i b))

noncomputable def burden (L : List (Box d)) (e : Colors d) (c : Box d) :=
  area (fun y => gather (List.finRange d) (fun i => fee L e y i c))

theorem axis {L : List (Box d)} (h : Double L) (e : Colors d) (i : Fin d) :
    2*area (fun y => gather L (debt L e y i))=area (fun y => gather L (fee L e y i)) := by
  let f := fun y => gather L (debt L e y i)
  have k : (fun y => f y+f (flip i y))=fun y => gather L (fee L e y i) :=
    funext fun y => paired h e y i
  have r := congrArg area k
  rw [Marshjay.add,MaskShare.reindex,←Nat.two_mul] at r
  exact r

theorem exchange {L : List (Box d)} (h : Double L) (e : Colors d) :
    2*gather L (invoice L e)=gather L (burden L e) := by
  unfold invoice burden
  rw [MaskWeight.integrate,MaskWeight.integrate]
  simp only [MaskWeight.swap L (List.finRange d)]
  rw [←MaskWeight.integrate,←MaskWeight.integrate,←MaskWeight.mul]
  exact congrArg (gather (List.finRange d)) (funext (axis h e))

end Ternary.MaskProbe
