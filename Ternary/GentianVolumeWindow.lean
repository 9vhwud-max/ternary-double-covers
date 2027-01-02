import Ternary.GentianSignalUnit

/-! The census of a proposition on windows. -/
namespace Ternary.GentianVolume
open Cycle Lift
set_option maxHeartbeats 18150000
set_option maxRecDepth 18156

open Lower Chart FuchsiaSpread FuchsiaRule FuchsiaLetters
variable {n t m a H R : Nat} {v : Bool} {s e : Side} {x : Window n}
variable {B C : Box n} {A : List (Box n)} {α : Type} {L U : List α}
open GentianZone
open GentianWeights
open GentianLedger
open GentianTruncate
open GentianChannels
open GentianMeeting
open GentianEdge
open GentianBudget
open GentianShift
open GentianProject
open GentianHead
open GentianSplit
open GentianTail
open GentianOrder
open GentianLift
open GentianCombine
open GentianEnergy
open GentianVariance
open GentianSquare
open GentianDrift
open GentianCeiling
open FuchsiaLocal (part)
open FuchsiaSelect (flag paidFlag)
open FuchsiaTransfer (CoMarks)
variable {l : Nat}
open GentianBalance
open GentianFilter
open GentianCost
open GentianSelect
open GentianScope
open GentianMarks
open GentianSignal
noncomputable def volume (D : Window n → Prop) :=
  census 1 1 (fun x => flag (D x))

theorem vol_add {D E F : Window n → Prop} (h : ∀ x, D x → E x ∨ F x) :
    volume D≤volume E+volume F := by
  unfold volume
  rw [←census_add]
  apply census_mono
  intro x
  apply paidFlag
  intro e
  rcases h x e with k|k
  · unfold flag
    rw [ite_eq_left k]
    omega
  · unfold flag
    rw [ite_eq_left k]
    omega

end Ternary.GentianVolume
