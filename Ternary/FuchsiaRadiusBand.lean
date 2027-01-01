import Ternary.FuchsiaSymmetryRank

/-! The near-half distance threshold. -/
namespace Ternary.FuchsiaRadius
open Cycle Lift
set_option maxHeartbeats 17820000
set_option maxRecDepth 17826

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
def Rim (B C : Box n) :=
  n≤4*pairs B ∧ 2*P*pairs B≤4*P*distance B C+pairs B

def Short (B C : Box n) := 140*K*contrary B C≤pairs B+K*loss C B

def level (n : Nat) := n/(4*K)

theorem level_le (n : Nat) : 4*K*level n≤n := Nat.mul_div_le _ _

theorem level_rank (r : n≤4*pairs B) : K*level n≤pairs B := by
  have := level_le n
  simp only [show K=1180591620717411303424 by decide] at *
  omega

end Ternary.FuchsiaRadius
