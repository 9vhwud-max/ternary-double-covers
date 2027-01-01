import Ternary.FuchsiaSampleUniform

/-! The star-free list counts two owners at every ternary point. -/
namespace Ternary.FuchsiaPortal
open Cycle Lift
set_option maxHeartbeats 17760000
set_option maxRecDepth 17766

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
theorem union (A : List (Box n)) (x : Point n) :
    total A (fun B => hit B x*hit B x)=tally A x := by
  have b (B : Box n) : hit B x*hit B x=hit B x := by
    have p := bit false (embed x) B
    rw [physical] at p
    rcases (by omega : hit B x=0 ∨ hit B x=1) with g|g <;> simp [g]
  simp only [b,total,tally]

theorem lift (A : List (Box n)) :
    total A (room false) = census 1 1 (fun x => total A
      (fun B => seen false x B*seen false x B)) := by
  rw [census_total]
  apply congrArg (total A)
  funext B
  exact (FuchsiaLetters.self false B).symm

end Ternary.FuchsiaPortal
