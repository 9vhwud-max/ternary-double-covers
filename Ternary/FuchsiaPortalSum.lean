import Ternary.FuchsiaPortalPoint

/-! Total capacity for both types of site. -/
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
theorem brightMass (A : List (Box n)) :
    total A (room true)=A.length*2^n := by
  induction A with
  | nil => simp
  | cons B A ih =>
    rw [total_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    rfl

theorem present {x : Window n}
    (q : 0<total A (fun B => seen false x B * seen false x B)) :
    ∃ y, embed y=x := by
  induction A with
  | nil => simp at q
  | cons B A ih =>
    rw [total_cons] at q
    by_cases g : 0<seen false x B
    · exact FuchsiaOverlap.bare x B g
    exact ih (by rw [show seen false x B=0 by omega,Nat.zero_mul] at q; omega)

end Ternary.FuchsiaPortal
