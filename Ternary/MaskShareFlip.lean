import Ternary.MaskShareContact

/-! Pair the two binary samples through a given reference point. -/
namespace Ternary.MaskShare
open Cycle Lift
set_option maxHeartbeats 9010000
set_option maxRecDepth 9016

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
def changeAt (i : Fin d) : Bits d := fun j => decide (j=i)

def flip (i : Fin d) (y : Bits d) := shift (changeAt i) y

theorem turn (i : Fin d) (y : Bits d) : flip i y i=(!y i) := by
  simp [flip,shift,changeAt]

theorem still {i j : Fin d} (h : j≠i) (y : Bits d) : flip i y j=y j := by
  simp [flip,shift,changeAt,h]

theorem twice (i : Fin d) (y : Bits d) : flip i (flip i y)=y := by
  funext j
  by_cases h : j=i
  · subst j; simp [turn]
  simp [still h]

def edge (e : Colors d) (y : Bits d) (i : Fin d) := put (sample e y) i (e i)

theorem fixed (e : Colors d) (y : Bits d) (i : Fin d) :
    edge e (flip i y) i=edge e y i := by
  funext j
  by_cases h : j=i
  · subst j; simp [edge,Larkjay.self]
  simp [edge,Larkjay.other _ _ h,sample,still h]

theorem reindex (i : Fin d) (f : Bits d → Nat) :
    area (fun y => f (flip i y))=area f := translate _ _

end Ternary.MaskShare
