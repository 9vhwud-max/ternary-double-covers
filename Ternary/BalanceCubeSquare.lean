import Ternary.BalanceStepJump

/-! Lift a two-bit substitution to a ternary square. -/
namespace Ternary.BalanceCube
open Cycle Lift
set_option maxHeartbeats 8090000
set_option maxRecDepth 8096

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
open TagMass (total)
open TagJoint (flip)
open TagAngle (Quad Linear)
open TagObstruction (Pattern)
open Bronzejay (Balanced)
open BalanceCore (part spanCost same_sum smaller)
open Sandjay (along)
def fill2 {α : Type} (i j : Fin d) (x : Fin d → α) (y : Fin 2 → α) :=
  put (put x j (y 0)) i (y 1)

def pairWord (i j : Fin d) (w : Colors d) : Colors 2 :=
  fun k => if k=0 then w j else w i

def square (f : Bits d → Nat) (i j : Fin d) := along j (along i f)

theorem read (i j : Fin d) (w x : Colors d) (y : Colors 2) :
    fill2 i j (observe w x) (observe (pairWord i j w) y)=
      observe w (fill2 i j x y) := by
  simp only [fill2,see_edit]
  rfl

theorem price (f : Bits d → Nat) (i j : Fin d) (x : Bits d) :
    area (n:=2) (fun y => f (fill2 i j x y))=square f i j x := by
  change (f (put (put x j false) i false)+f (put (put x j false) i true))+
    (f (put (put x j true) i false)+f (put (put x j true) i true))=_
  unfold square along
  omega

end Ternary.BalanceCube
