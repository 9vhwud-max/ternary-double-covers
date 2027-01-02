import Ternary.GentianVarianceExact

/-! Centering a capped observable at half its range. -/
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
theorem product_bound (p q F H R : Nat) (h : F≤H) :
    4*R*(p*F)+2*R*H*q≤4*R*(q*F)+2*R*H*p+H*(gap p q+R^2) := by
  rcases Nat.le_total p q with e|e
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le e
    have z : gap p (p+c)=c^2 := by
      rw [gap,Nat.sub_eq_zero_of_le (by omega),Nat.add_sub_cancel_left]
      simp
    rw [z]
    have g : 2*R*c≤R^2+c^2 := by have := identity R c; omega
    have := Nat.mul_le_mul_left H g
    grind
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le e
    have z : gap (q+c) q=c^2 := by
      rw [gap,Nat.add_sub_cancel_left,Nat.sub_eq_zero_of_le (by omega)]
      simp
    rw [z]
    have g : 2*R*c≤R^2+c^2 := by have := identity R c; omega
    have a := Nat.mul_le_mul_left H g
    have b := Nat.mul_le_mul_left (4*R*c) h
    grind

end Ternary.GentianSquare
