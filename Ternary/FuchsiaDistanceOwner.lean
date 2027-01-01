import Ternary.FuchsiaDistanceWide

/-! A single test of both covering occurrences. -/
namespace Ternary.FuchsiaDistance
open Cycle Lift
set_option maxHeartbeats 17800000
set_option maxRecDepth 17806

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
theorem both (h : Double A) (j : Nat) :
    low*2^j*FuchsiaOverlap.trits (fun x => flag (Owners A (Far j) x))≤
      high*(2*3^n) := ownerTest h j _ (fun _ _ => owner)

end Ternary.FuchsiaDistance
