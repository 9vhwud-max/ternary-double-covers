import Ternary.GentianSquareProduct

/-! The quadratic cost of an oriented excess. -/
namespace Ternary.GentianSquare
open Cycle Lift
set_option maxHeartbeats 18050000
set_option maxRecDepth 18056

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
theorem local_excess (H R : Nat) (v : Bool) (B : Box n) (A : List (Box n))
    (x : Window n) :
    4*R*drift H v B A x+2*R*H*degree (!v) B x ≤
    4*R*drift H (!v) B A x+2*R*H*degree v B x+H*(energy v B x+R^2) :=
  product_bound _ _ _ _ _ (room_left H _)

end Ternary.GentianSquare
