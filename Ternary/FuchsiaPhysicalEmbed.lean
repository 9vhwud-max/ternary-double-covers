import Ternary.FuchsiaExactCensus

/-! Expressing a ternary event in the observation alphabet. -/
namespace Ternary.FuchsiaPhysical
open Cycle Lift
set_option maxHeartbeats 17780000
set_option maxRecDepth 17786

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
theorem distinct {x y : Point n} (p : embed x=embed y) : x=y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have f : some x.1=some y.1 := congrArg Prod.fst p
    exact Prod.ext (Option.some.inj f) (ih (congrArg Prod.snd p))

def written (D : Point n → Prop) (x : Window n) := ∃ y, embed y=x ∧ D y

theorem readBack (D : Point n → Prop) (y : Point n) :
    written D (embed y)=D y := by
  apply propext
  constructor
  · rintro ⟨x,t,h⟩
    exact distinct t ▸ h
  · exact fun h => ⟨y,rfl,h⟩

end Ternary.FuchsiaPhysical
