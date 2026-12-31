import Ternary.MaskQuietMass

/-! Replace the vertex sum by a sum over actual partners. -/
namespace Ternary.MaskQuiet
open Cycle Lift
set_option maxHeartbeats 9160000
set_option maxRecDepth 9166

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
open MaskEdge (Low credit quiet lowCount blank cost)
open MaskCriterion (Single)
open MaskBridge (SameOutside)
open MaskLayout (bill common Meet)
theorem split (L : List (Box d)) (e : Colors d) (i : Fin d) (c : Box d) (y : Bits d) :
    fee L e y i c=gather L (fun b => bill e i b c y) := by
  unfold fee bill
  rw [Nat.mul_comm,←MaskWeight.mul]
  simp only [Nat.mul_comm]

theorem formula (L : List (Box d)) {e : Colors d} {i : Fin d} {c : Box d}
    (h : Single e c i) : burden L e c=gather L (mass e i c) := by
  rw [MaskEcho.focus L h]
  simp only [MaskQuiet.split]
  rw [←MaskWeight.integrate]
  simp only [MaskQuiet.size]

end Ternary.MaskQuiet
