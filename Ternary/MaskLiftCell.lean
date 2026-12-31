import Ternary.MaskFreeWide

/-! Count Boolean faces by a product over their free axes. -/
namespace Ternary.MaskLift
open Cycle Lift
set_option maxHeartbeats 9080000
set_option maxRecDepth 9086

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
open MaskProbe (debt fee invoice burden)
open MaskRule (tip row)
open TagLift (bonus)
def cell (M y z : Bits d) :=
  MaskSpot.prod (fun i => if M i=true ∨ z i=y i then 1 else 0)

theorem count (M y : Bits d) : area (cell M y)=bonus M := by
  let f (i : Fin d) (b : Bool) := if M i=true ∨ b=y i then 1 else 0
  change area (fun z => MaskSpot.prod (fun i => f i (z i)))=_
  rw [MaskSpot.integrate]
  unfold f
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [MaskSpot.prod,bonus]
    refine congr (congrArg Nat.mul ?_) ?_
    · cases v : M 0 <;> cases w : y 0 <;> rfl
    exact ih (Marshjay.cut M) (Marshjay.cut y)

theorem inside {M y z : Bits d} (h : ∀ i, M i=false → z i=y i) :
    cell M y z=1 := by
  have k : (fun i : Fin d => if M i=true ∨ z i=y i then 1 else 0)=fun _ => 1 := by
    funext i
    cases v : M i
    · simp [h i v]
    simp
  unfold cell
  rw [k]
  clear h k M y z
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [MaskSpot.prod,Nat.one_mul]; exact ih

end Ternary.MaskLift
