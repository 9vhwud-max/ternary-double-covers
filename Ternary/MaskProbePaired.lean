import Ternary.MaskQueryCharge

/-! Send both endpoint debts to the same third-point occurrences. -/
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
noncomputable def debt (L : List (Box d)) (e : Colors d) (y : Bits d)
    (i : Fin d) (b : Box d) :=
  if gather L (crosses e y i)=0 then spans e y i b else 0

noncomputable def fee (L : List (Box d)) (e : Colors d) (y : Bits d)
    (i : Fin d) (c : Box d) := gather L (spans e y i)*only e y i c

theorem debts (L : List (Box d)) (e : Colors d) (y : Bits d) (i : Fin d) :
    gather L (debt L e y i)=
      if gather L (crosses e y i)=0 then gather L (spans e y i) else 0 := by
  unfold debt
  split
  · rfl
  have z (K : List (Box d)) : gather K (fun _ => 0)=0 := by
    induction K with
    | nil => rfl
    | cons b K ih => change 0+gather K (fun _ => 0)=0; rw [ih]
  exact z L

theorem paired {L : List (Box d)} (h : Double L) (e : Colors d) (y : Bits d) (i : Fin d) :
    gather L (debt L e y i)+gather L (debt L e (flip i y) i)=gather L (fee L e y i) := by
  have t := MaskQuery.total h e (flip i y) i
  rw [MaskQuery.same_span] at t
  rw [debts,debts,MaskQuery.same_span]
  unfold fee
  rw [MaskWeight.mul]
  exact MaskQuery.charge _ _ _ _ (MaskQuery.total h e y i) t (MaskQuery.price h e y i)

end Ternary.MaskProbe
