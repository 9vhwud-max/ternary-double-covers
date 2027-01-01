import Ternary.FuchsiaSymmetrySlope

/-! Testing either order of a co-marked pair. -/
namespace Ternary.FuchsiaSymmetry
open Cycle Lift
set_option maxHeartbeats 17810000
set_option maxRecDepth 17816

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
def Either (R : Box n → Box n → Prop) (B C : Box n) := R B C ∨ R C B

theorem exchange (A : List (Box n)) (R : Box n → Box n → Prop) :
    CoMarks A (Either R)=CoMarks A R := by
  funext x
  apply propext
  constructor
  · rintro ⟨B,u,C,v,b,c,h|h⟩
    · exact ⟨B,u,C,v,b,c,h⟩
    · exact ⟨C,v,B,u,c,b,h⟩
  · rintro ⟨B,u,C,v,b,c,h⟩
    exact ⟨B,u,C,v,b,c,Or.inl h⟩

end Ternary.FuchsiaSymmetry
