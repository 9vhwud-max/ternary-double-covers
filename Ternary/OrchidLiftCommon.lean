import Ternary.OrchidLiftPull

/-! A single small word represents all sections simultaneously. -/
namespace Ternary.OrchidLift
open Cycle Lift
set_option maxHeartbeats 21770000
set_option maxRecDepth 21776

open Lower Chart
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineRail NerineTwo NerineWide OleariaFace OleariaShare OleariaScope
variable {α : Type} {X Y Z U V W : List α} {x y z : α}
variable {p q s t : α → Bool} {P : List (α → Bool)}
variable {C : List (Col α)} {c A B : Col α} {d k n : Nat}
variable {i j a b e f : Fin 3}
open OrchidSilence
open OrchidUnit
open OrchidWitness
open OrchidTest
open OrchidCost
open OrchidLines
open OrchidMoney
open OrchidMass
open OrchidScreen
theorem common (h : Thin C Y) :
    ∃ W, W.Sublist Y ∧ 2^C.length*W.length≤Y.length ∧ ExactSample C Y W := by
  induction C generalizing Y with
  | nil => exact ⟨Y,.refl _,by simp,by simp [ExactSample]⟩
  | cons c C ih =>
    obtain ⟨i,b,v,t⟩ := OrchidScreen.choose h
    obtain ⟨W,g,u,e⟩ := ih v
    refine ⟨W,g.trans List.filter_sublist,?_,pull b e⟩
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
    omega

end Ternary.OrchidLift
