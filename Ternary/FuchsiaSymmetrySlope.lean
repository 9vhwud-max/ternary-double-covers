import Ternary.FuchsiaDistanceOwner

/-! Keeping the gain for a whole loss of singletons. -/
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
def Tilted (j : Nat) (B C : Box n) :=
  pairs B≤pairs C ∧
  K*j+n+P*pairs B+70*K*contrary B C ≤
    6*pairs B+2*P*distance B C+4*Q*loss C B

theorem aligned (p : Tilted j B C) : Large true j B C := by
  obtain ⟨g,h⟩ := p
  have u := Nat.mul_le_mul (show 3*P≤Q by decide) (orient g)
  unfold Large earn spend
  simp only [opt,ite_true]
  rw [show 5*Q*loss C B=4*Q*loss C B+Q*loss C B by grind]
  omega

end Ternary.FuchsiaSymmetry
