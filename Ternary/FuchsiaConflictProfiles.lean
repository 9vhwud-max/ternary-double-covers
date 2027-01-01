import Ternary.FuchsiaRadiusForce

/-! A broad change of pair support. -/
namespace Ternary.FuchsiaConflict
open Cycle Lift
set_option maxHeartbeats 17830000
set_option maxRecDepth 17836

open Lower Chart SorrelOrder
open SorrelStep (leak)
open SorrelBand (Fee Plan Symbol Positive)
open SorrelTotal (fee load)
open SorrelScale (product rate cash)
open SorrelConstant (shrink)
open SorrelSum (tot)
variable {m n j l k : Nat} {a b c : Rat}
variable {A : List (Box n)} {B C : Box n} {s e : Side} {v : Bool}
open FuchsiaBasis
open FuchsiaStep
open FuchsiaRows
open FuchsiaRule
open FuchsiaProduct
open FuchsiaLetters
open FuchsiaSpread
open FuchsiaGain
open FuchsiaRecord
open FuchsiaBlocks
open FuchsiaCost
open FuchsiaMultiply
open FuchsiaCount
open FuchsiaLedger
open FuchsiaLocal
open FuchsiaSelect
open FuchsiaThreshold
open FuchsiaSample
open FuchsiaPortal
open FuchsiaExact
open FuchsiaPhysical
open FuchsiaTransfer
open FuchsiaSymmetry
open FuchsiaRadius
def Shift (B C : Box n) := n≤1073741824*loss C B

def Few (B C : Box n) := 280*contrary B C≤loss C B

theorem rankShift (r : Shift B C) : 8*level n≤loss C B := by
  have := level_le n
  unfold Shift at r
  simp only [show K=1180591620717411303424 by decide] at *
  omega

end Ternary.FuchsiaConflict
