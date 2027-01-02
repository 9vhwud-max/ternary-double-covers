import Ternary.NemesiaBinaryVertices

/-! Use the ternary Boolean sum as the affine translation operation. -/
namespace Ternary.NemesiaBinary
open Cycle Lift
set_option maxHeartbeats 20790000
set_option maxRecDepth 20796

open Lower Chart
variable {α : Type} {d n k m : Nat} {X Y Z : List α}
open NemesiaColumn NemesiaTrace NemesiaChange NemesiaStage
variable {Q R : List (Col α)} {q : Col α} {D : Move α}
open NemesiaLabel
open NemesiaEncode
open NemesiaWord
open NemesiaPoint
open NemesiaMatch
open NemesiaRealize

def move : (n : Nat) → Move (Key n)
  | 0,_,_,_ => ()
  | n+1,a,b,w => (a.1 ^^ b.1 ^^ w.1, move n a.2 b.2 w.2)

theorem head_step (a b : Key (n+1)) (t : Bool) :
    move (n+1) a b ∘ putBit t =
      putBit (a.1 ^^ b.1 ^^ t) ∘ move n a.2 b.2 := by
  funext z
  rfl

end Ternary.NemesiaBinary
