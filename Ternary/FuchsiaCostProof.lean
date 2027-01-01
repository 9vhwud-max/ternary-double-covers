import Ternary.FuchsiaTableSparse

/-! Charging a coordinate in either observation. -/
namespace Ternary.FuchsiaCost
open Cycle Lift
set_option maxHeartbeats 17680000
set_option maxRecDepth 17686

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
theorem paid (v : Bool) (s e : Side) : Pay v s e := by
  cases s with
  | one x =>
    rcases FuchsiaTable.singleRow v x e with h|h|h|h
    · exact empty h
    · exact useRatio h keep
    · exact useRatio h different
    · exact useRatio h wider
  | omitOne x =>
    rcases FuchsiaTable.pairsRow v x e with h|h|h|h
    · exact empty h
    · exact useRatio h repeatPair
    · exact useRatio h movePair
    · exact useRatio h tightPair

end Ternary.FuchsiaCost
