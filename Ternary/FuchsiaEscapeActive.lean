import Ternary.FuchsiaEscapeBoth

/-! Applying both tests to all pairs, including repetitions. -/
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
def Simultaneous (A : List (Box n)) (x : Window n) :=
  ∀ B∈A, ∀ C∈A, vol x B=1 → vol x C=1 → pairs B≤pairs C → Strong B C

theorem geometry (A : List (Box n)) (x : Window n) :
    Simultaneous A x ↔ ¬Failure A x := by
  constructor
  · rintro p ⟨B,u,C,w,b,c,h|h⟩
    · have k := p B u C w b c h.1
      rcases h.2 with ⟨r,t⟩|⟨r,t⟩
      · exact Nat.not_lt.mpr t (k.1 r)
      · exact Nat.not_lt.mpr t (k.2 r)
    · have k := p C w B u c b h.1
      rcases h.2 with ⟨r,t⟩|⟨r,t⟩
      · exact Nat.not_lt.mpr t (k.1 r)
      · exact Nat.not_lt.mpr t (k.2 r)
  · intro p B u C w b c r
    exact necessaryPair p u w b c r

end Ternary.FuchsiaEscape
