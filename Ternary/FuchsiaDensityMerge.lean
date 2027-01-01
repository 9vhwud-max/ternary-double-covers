import Ternary.FuchsiaConflictCross

/-! Both reasons for charging a pair in a single test. -/
namespace Ternary.FuchsiaDensity
open Cycle Lift
set_option maxHeartbeats 17840000
set_option maxRecDepth 17846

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
open FuchsiaConflict
def Strained (B C : Box n) :=
  pairs B≤pairs C ∧ ((Rim B C ∧ Short B C) ∨ (Shift B C ∧ Few B C))

theorem toTest (t : Strained B C) : Large true (level n) B C := by
  obtain ⟨r,h|h⟩ := t
  · exact aligned (costRim r h.1 h.2)
  · exact aligned (costShift r h.1 h.2)

end Ternary.FuchsiaDensity
