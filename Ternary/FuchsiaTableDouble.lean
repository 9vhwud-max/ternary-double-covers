import Ternary.FuchsiaBlocksSingle

/-! Every trit choice at a paired reference side. -/
namespace Ternary.FuchsiaTable
open Cycle Lift
set_option maxHeartbeats 17670000
set_option maxRecDepth 17676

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
theorem pairsRow (v : Bool) (x : Fin 3) (e : Side) :
    cell v (.omitOne x) e=0 ∨
      Fits v (.omitOne x) e 6 (1+P) norm⁻¹ ∨
      Fits v (.omitOne x) e (6+2*P) (1+P) ((1+tilt)*norm⁻¹) ∨
      Fits v (.omitOne x) e 6 (1+P+3*P) ((1-tilt)*norm⁻¹) := by
  cases e with
  | one y => revert v x y; decide +kernel
  | omitOne y => revert v x y; decide +kernel

end Ternary.FuchsiaTable
