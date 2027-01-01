import Ternary.FuchsiaPhysicalCount

/-! The pair test over the physical cube. -/
namespace Ternary.FuchsiaTransfer
open Cycle Lift
set_option maxHeartbeats 17790000
set_option maxRecDepth 17796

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
def Owners (A : List (Box n)) (R : Box n → Box n → Prop) (x : Point n) :=
  ∃ B∈A, ∃ C∈A, hit B x=1 ∧ hit C x=1 ∧ R B C

theorem ownerTest (h : Double A) (j : Nat) (R : Box n → Box n → Prop)
    (t : ∀ B C, R B C → Large false j B C) :
    low*2^j*FuchsiaOverlap.trits (fun x => flag (Owners A R x))≤high*(2*3^n) := by
  rw [←FuchsiaPhysical.measure]
  apply ownerSites h
  rintro x ⟨y,rfl,B,u,C,w,b,c,r⟩
  refine ⟨B,u,?_,C,w,?_,t B C r⟩
  · rw [physical,b]
  · rw [physical,c]

end Ternary.FuchsiaTransfer
