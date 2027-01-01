import Ternary.FuchsiaPortalSum

/-! The total physical capacity. -/
namespace Ternary.FuchsiaExact
open Cycle Lift
set_option maxHeartbeats 17770000
set_option maxRecDepth 17776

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
theorem tritTotal (n a : Nat) :
    FuchsiaOverlap.trits (n:=n) (fun _ => a)=a*3^n := by
  induction n generalizing a with
  | zero => simp [FuchsiaOverlap.trits]
  | succ n ih =>
    rw [FuchsiaOverlap.trits,ih,Nat.pow_succ]
    grind

theorem physicalMass (h : Double A) : total A (room false)=2*3^n := by
  rw [FuchsiaPortal.lift,FuchsiaOverlap.erase _ (fun _ q => present q)]
  unfold Double at h
  simp only [physical,FuchsiaPortal.union,h,tritTotal]

end Ternary.FuchsiaExact
