import Ternary.GentianEnergySquare

/-! The quadratic change on two opposite faces. -/
namespace Ternary.GentianEnergy
open Cycle Lift
set_option maxHeartbeats 18030000
set_option maxRecDepth 18036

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
theorem square_step (p q t : Nat) :
    gap (t+p) q+gap p (t+q)=2*gap p q+2*t^2 := by
  have h := identity (t+p) q
  have k := identity p (t+q)
  have l := identity p q
  grind

def energy (v : Bool) (B : Box n) (x : Window n) := gap (degree v B x) (degree (!v) B x)

theorem pair (v : Bool) (B : Box (n+1)) (x : Window n) :
    energy v B (endAt B.1 v,x)+energy v B (endAt B.1 (!v),x)=
    2*energy v B.2 x+2*(1-isPair B.1)^2 := by
  have f := degrees v B x
  unfold energy
  rw [f.1,f.2.1,f.2.2.1,f.2.2.2,square_step]

end Ternary.GentianEnergy
