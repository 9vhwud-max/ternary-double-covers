import Ternary.ShoebillStep

/-! Sum over the first choice and account for all ways of pointing a star subset. -/
namespace Ternary.Shoebill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}
open Bowerbird
variable {α : Type} {S : List α} {f : α → Signal d} {g : α → Signal (d+1)}

theorem unit_count (k s z : Nat) : mixCount k z s 0=bin s k*z := by
  cases k with
  | zero => simp [mixCount,bin]
  | succ k => simp [mixCount,Nat.mul_comm]

namespace Rate

theorem formula (b : Rate (d+1)) (i : Fin (d+1)) (k : Nat) :
    (b.residual i).measure k=
      mixCount k b.m (b.singles-1) b.changes*(1-b.r i)+bin b.singles k*b.l i := by
  have y := b.split_singles i
  have p := b.bounded i
  have q := b.small i
  by_cases h : b.r i=0
  · have r : (b.residual i).singles=b.singles-1 := by omega
    have t : (b.residual i).m=b.m := ite_eq_left h
    rw [measure,r,t,b.split_changes,ite_eq_left h,h,show b.l i=0 by omega]
    simp
  have r : (b.residual i).singles=b.singles := by omega
  have t : (b.residual i).m=b.l i := ite_eq_right h
  rw [measure,r,t,b.split_changes,ite_eq_right h,show b.r i=1 by omega,unit_count]
  simp

theorem sum_residual (b : Rate (d+1)) (k : Nat) :
    sumI (fun i => (b.residual i).measure k)=(k+1)*b.measure (k+1) := by
  simp only [formula,sumI_add,sumI_mul]
  rw [show sumI (fun i => 1-b.r i)=b.singles from rfl,
    show sumI b.l=b.changes from rfl,Nat.mul_comm _ b.singles,Nat.mul_comm _ b.changes]
  exact recur _ _ _ _

end Rate

end Ternary.Shoebill
