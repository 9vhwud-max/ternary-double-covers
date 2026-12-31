import Ternary.MaskBridgeSwitch

/-! The joint mask preserves both physical contacts. -/
namespace Ternary.MaskLayout
open Cycle Lift
set_option maxHeartbeats 9150000
set_option maxRecDepth 9156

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
def common (e : Colors d) (b c : Box d) : Bits d := fun j => mask e b j && mask e c j

noncomputable def bill (e : Colors d) (i : Fin d) (b c : Box d) (y : Bits d) :=
  spans e y i b*only e y i c

def Meet (e : Colors d) (i : Fin d) (b c : Box d) := ∃ y, 0<bill e i b c y

theorem factors {e : Colors d} {i : Fin d} {b c : Box d} {y : Bits d}
    (a : 0<bill e i b c y) : 0<spans e y i b ∧ 0<only e y i c := by
  constructor
  · exact Nat.pos_of_ne_zero fun u => by simp [bill,u] at a
  exact Nat.pos_of_ne_zero fun u => by simp [bill,u] at a

theorem inside {e : Colors d} {i : Fin d} {b c : Box d} {y z : Bits d}
    (a : 0<bill e i b c y) (p : SameOutside (common e b c) y z) :
    bill e i b c z=1 := by
  obtain ⟨u,v⟩ := factors a
  have f : SameOutside (mask e b) y z := fun j h => p j (by simp [common,h])
  have g : SameOutside (mask e c) y z := fun j h => p j (by simp [common,h])
  rw [bill,MaskBridge.through u f,MaskBridge.switch v g]

end Ternary.MaskLayout
