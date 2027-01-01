import Ternary.FuchsiaPhysicalEmbed

/-! Exact agreement of both event counts. -/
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
theorem necessary {p : Prop} (g : 0<flag p) : p := by
  unfold flag at g
  split at g
  · assumption
  · omega

theorem measure (D : Point n → Prop) :
    census 1 1 (fun x => flag (written D x))=
      FuchsiaOverlap.trits (fun y => flag (D y)) := by
  rw [FuchsiaOverlap.erase]
  · simp only [readBack]
  · intro x g
    obtain ⟨y,t,_⟩ := necessary g
    exact ⟨y,t⟩

end Ternary.FuchsiaPhysical
