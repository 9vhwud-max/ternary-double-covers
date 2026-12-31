import Ternary.MaskFlowApex

/-! Compare wide spans with the continuations through the reference letter. -/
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
def crosses (e : Colors d) (y : Bits d) (i : Fin d) (b : Box d) :=
  base e y b*apex e y i b

def stays (e : Colors d) (y : Bits d) (i : Fin d) (b : Box d) :=
  base e y b*base e (flip i y) b

noncomputable def spans (e : Colors d) (y : Bits d) (i : Fin d) (b : Box d) : Nat := by
  classical
  exact if Wide (mask e b) then stays e y i b else 0

theorem same_span (e : Colors d) (y : Bits d) (i : Fin d) :
    spans e (flip i y) i=spans e y i := by
  funext b
  simp only [spans,stays,twice,Nat.mul_comm]

theorem total {L : List (Box d)} (h : Double L) (e : Colors d) (y : Bits d) (i : Fin d) :
    gather L (spans e y i)+gather L (crosses e y i)≤2 := by
  rw [←MaskWeight.add]
  calc
    _ ≤ gather L (base e y) := by
      apply MaskWeight.increase
      intro b _
      have u : spans e y i b≤stays e y i b := by
        unfold spans; split
        · exact Nat.le_refl _
        exact Nat.zero_le _
      exact Nat.le_trans (Nat.add_le_add u (Nat.le_refl _)) (MaskFlow.bound e y i b).1
    _ = 2 := h _

end Ternary.MaskQuery
