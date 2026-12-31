import Ternary.RosejayEverywhere

/-! Evaluate the cost of a nonvanishing square in every fibre. -/
namespace Ternary.Sandjay
open Cycle Lift
set_option maxHeartbeats 7120000
set_option maxRecDepth 7126

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay
open Rainjay
open Reedjay
variable {k : Nat}
open Juniperjay
open Skyjay
open Fawnjay
open Rosejay

def along (i : Fin d) (f : Bits d → Nat) (x : Bits d) :=
  f (put x i true)+f (put x i false)

def unitBit (i : Fin d) : Bits d := fun j => decide (j=i)

theorem toggle (i : Fin d) (x : Bits d) :
    shift (unitBit i) x=put x i (!x i) := by
  funext j
  by_cases e : j=i <;> simp [unitBit,shift,put,e]

theorem axis (i : Fin d) (f : Bits d → Nat) :
    area (along i f)=2*area f := by
  have q : along i f=fun x => f x+f (shift (unitBit i) x) := by
    funext x
    rw [toggle,along]
    have e := same x i
    cases h : x i <;> rw [h] at e <;> simp [e,Nat.add_comm]
  rw [q,Marshjay.add,translate]
  omega

theorem per_row {f : Bits d → Nat} {i j : Fin d}
    (z : ∀ x, bend f i j x≠0) : 2^d≤4*area f := by
  have m : area (n:=d) (fun _ => 1) ≤ area (along j (along i f)) := by
    apply mono
    intro x
    have t := contrast_count f i j x (z x)
    unfold along
    omega
  rw [axis,axis,Marshjay.const] at m
  omega

end Ternary.Sandjay
