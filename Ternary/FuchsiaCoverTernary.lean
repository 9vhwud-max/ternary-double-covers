import Ternary.FuchsiaCoverOverlap

/-! The simultaneous physical-owner estimate at the same scale. -/
namespace Ternary.FuchsiaCover
open Cycle Lift
set_option maxHeartbeats 17860000
set_option maxRecDepth 17866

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
open FuchsiaDensity
open FuchsiaEscape
def Fast (B C : Box n) :=
  n≤4*pairs B ∧ P*pairs B+3*P*loss B C≤2*P*distance B C+pairs B

theorem points (h : Double A) :
    2^level n*FuchsiaOverlap.trits (fun x => flag (Owners A Fast x))≤6*3^n := by
  have s : ∀ (B C : Box n), Fast B C → Large false (level n) B C :=
    fun _ _ t => FuchsiaDistance.owner ⟨t.1,level_rank t.1,t.2⟩
  have b := ownerTest h (level n) Fast s
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<low)
  rw [←Nat.mul_assoc,←Nat.mul_assoc]
  rw [←Nat.mul_assoc high] at b
  exact Nat.le_trans b (Nat.mul_le_mul_right _ (by decide))

end Ternary.FuchsiaCover
