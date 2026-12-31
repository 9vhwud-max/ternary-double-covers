import Ternary.MaskQueryCross

/-! Compute the precise cost at the two ends of the edge. -/
namespace Ternary.MaskQuery
open Cycle Lift
set_option maxHeartbeats 9030000
set_option maxRecDepth 9036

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
theorem price {L : List (Box d)} (h : Double L) (e : Colors d) (y : Bits d) (i : Fin d) :
    gather L (crosses e y i)+gather L (crosses e (flip i y) i)+
      gather L (only e y i)=2 := by
  rw [←MaskWeight.add,←MaskWeight.add]
  have r (b : Box d) : crosses e y i b+crosses e (flip i y) i b+only e y i b=
      apex e y i b := by
    simp only [crosses,apex,fixed]
    exact (MaskFlow.bound e y i b).2
  simp only [r]
  exact h _

theorem charge (w a b v : Nat) (p : w+a≤2) (q : w+b≤2) (r : a+b+v=2) :
    (if a=0 then w else 0)+(if b=0 then w else 0)=w*v := by
  by_cases t : w=0
  · simp [t]
  by_cases u : w=1
  · rw [u]; split <;> split <;> omega
  have u2 : w=2 := by omega
  rw [u2]; split <;> split <;> omega

end Ternary.MaskQuery
