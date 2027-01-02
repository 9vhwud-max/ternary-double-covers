import Ternary.OrchidCostPay

/-! Charge a missed middle point on each occurrence. -/
namespace Ternary.OrchidLines
open Cycle Lift
set_option maxHeartbeats 21730000
set_option maxRecDepth 21736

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
def occ (Y : List α) (p : α → Bool) := (Y.filter p).length

def miss (Y : List α) (p s : α → Bool) :=
  occ Y (fun x => p x && !s x)

def debtL (Y : List α) (p q s : α → Bool) :=
  miss Y p s+miss Y q s

def Limited (Y : List α) (p q s : α → Bool) :=
  ∀ y∈Y, p y=true → q y=true → s y=false

theorem step_occ (x : α) (Y : List α) (p : α → Bool) :
    occ (x::Y) p=(p x).toNat+occ Y p := by
  cases h : p x <;> simp [occ,h,Nat.add_comm]

end Ternary.OrchidLines
