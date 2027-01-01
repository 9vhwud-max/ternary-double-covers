import Ternary.FuchsiaDensityJoint

/-! Two simultaneous strict inequalities outside the exceptional set. -/
namespace Ternary.FuchsiaEscape
open Cycle Lift
set_option maxHeartbeats 17850000
set_option maxRecDepth 17856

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
def Strong (B C : Box n) :=
  (Rim B C → pairs B+K*loss C B<140*K*contrary B C) ∧
  (Shift B C → loss C B<280*contrary B C)

theorem necessaryPair {x : Window n} (g : ¬Failure A x)
    (u : B∈A) (w : C∈A) (b : vol x B=1) (c : vol x C=1)
    (r : pairs B≤pairs C) : Strong B C := by
  have e : ¬Strained B C :=
    fun h => g ⟨B,u,C,w,b,c,Or.inl h⟩
  constructor
  · intro h
    exact Nat.lt_of_not_le (fun q => e ⟨r,Or.inl ⟨h,q⟩⟩)
  · intro h
    exact Nat.lt_of_not_le (fun q => e ⟨r,Or.inr ⟨h,q⟩⟩)

end Ternary.FuchsiaEscape
