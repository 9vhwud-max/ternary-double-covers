import Ternary.InkbirdCancel

/-! Binary prices and a signed interpolation using one absent letter. -/
namespace Ternary.Amberjay
open Cycle Lift
set_option maxHeartbeats 7190000
set_option maxRecDepth 7196

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord)
open Marshjay Larkjay
variable {d k : Nat}
open Greenjay
open Inkbird (Square Margins)

def onTag (e : Hue) (s : Side) : Int :=
  if tag s=e then sign s else 0

/-- The binary price of a side: 0 or 2 at the selected tag, otherwise 1. -/
def price (e : Hue) (s : Side) (y : Bool) : Nat :=
  if tag s=e then (if y=Snowjay.bit s then 2 else 0) else 1

theorem both (e : Hue) (s : Side) : price e s true+price e s false=2 := by
  cases s <;> rename_i a <;> revert e a <;> decide

theorem change (e : Hue) (s : Side) :
    (price e s true : Int)-price e s false=2*onTag e s := by
  cases s <;> rename_i a <;> revert e a <;> decide

def skip (e t : Hue) : Int := if t=e then 0 else 1

theorem skip_total (e : Hue) : total (skip e)=2 := by revert e; decide

theorem skip_use (e : Hue) (s : Side) :
    dot (skip e) s=price e s false := by
  cases s <;> rename_i a <;> revert e a <;> decide

/-- Assign an excess or a deficit to a tag known not to occur. -/
def extend (e g : Hue) (y : Bool) (t : Hue) : Int :=
  if e=g then skip g t else if t=e then (if y then 2 else 0)
  else if t=g then (if y then -1 else 1) else 1

theorem signed_total (e g : Hue) (y : Bool) : total (extend e g y)=2 := by
  revert e g y
  decide

theorem signed_use (e g : Hue) (y : Bool) (s : Side) (h : tag s≠g) :
    dot (extend e g y) s=price e s y := by
  cases s <;> rename_i a <;> revert e g y a <;> decide

end Ternary.Amberjay
