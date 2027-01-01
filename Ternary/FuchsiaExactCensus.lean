import Ternary.FuchsiaExactVolume

/-! Transfer from an arbitrary pair to the full list. -/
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
theorem markedSites (h : Double A) (j : Nat) (D : Window n → Prop)
    (p : ∀ x, D x → Detected true j A x) :
    low*2^j*census 1 1 (fun x => flag (D x))≤high*(A.length*2^n) := by
  rw [←brightMass]
  exact cover h true j D p

theorem ownerSites (h : Double A) (j : Nat) (D : Window n → Prop)
    (p : ∀ x, D x → Detected false j A x) :
    low*2^j*census 1 1 (fun x => flag (D x))≤high*(2*3^n) := by
  rw [←physicalMass h]
  exact cover h false j D p

end Ternary.FuchsiaExact
