import Ternary.FuchsiaConflictProfiles

/-! A separate sufficient condition not using omission distance. -/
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
theorem costShift (r : pairs B≤pairs C) (t : Shift B C) (w : Few B C) :
    Tilted (level n) B C := by
  refine ⟨r,?_⟩
  have := rankShift t
  have b := pairs_le B
  unfold Shift at t
  unfold Few at w
  simp only [show K=1180591620717411303424 by decide,show P=68719476736 by decide,
      show Q=147573952589676412928 by decide] at *
  omega

end Ternary.FuchsiaConflict
