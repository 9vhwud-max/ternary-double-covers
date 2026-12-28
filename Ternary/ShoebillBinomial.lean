import Ternary.ShoebillTable

/-! A pointed-subset recurrence for a price and its moving columns. -/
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

def bin : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | s+1,k+1 => bin s k+bin s (k+1)

theorem split_bin (s k : Nat) : bin (s+1) (k+1)=bin s k+bin s (k+1) := rfl

theorem bin_step (s k : Nat) : (s+1)*bin s k=(k+1)*bin (s+1) (k+1) := by
  induction s generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [bin]
  | succ s ih =>
    cases k with
    | zero =>
      have u := ih 0
      simp only [bin] at u ⊢
      omega
    | succ k =>
      have u := ih k
      have v := ih (k+1)
      rw [split_bin (s+1) (k+1),Nat.add_mul,Nat.one_mul,Nat.mul_add (k+1+1),
        Nat.add_mul (k+1) 1 (bin (s+1) (k+1)),Nat.one_mul]
      conv => lhs;lhs;rw [bin,Nat.mul_add,u,v]
      rw [split_bin s k]
      omega

theorem pascal (s k : Nat) : s*bin (s-1) k=(k+1)*bin s (k+1) := by
  cases s with
  | zero => simp [bin]
  | succ s => exact bin_step s k

def mixCount (k m s l : Nat) : Nat :=
  match k with
  | 0 => m
  | j+1 => m*bin s (j+1)+l*bin s j

theorem recur (s k m l : Nat) :
    s*mixCount k m (s-1) l+l*bin s k=(k+1)*mixCount (k+1) m s l := by
  cases k with
  | zero =>
    have u := pascal s 0
    simp only [mixCount,bin,Nat.mul_one,Nat.zero_add,Nat.one_mul] at u ⊢
    rw [←u,Nat.mul_comm s m]
  | succ k =>
    simp only [mixCount,Nat.mul_add]
    rw [Nat.mul_left_comm s m,Nat.mul_left_comm s l,pascal,pascal,
      Nat.mul_left_comm (k+1+1) m,Nat.mul_left_comm (k+1+1) l,
      Nat.add_mul (k+1) 1 (bin s (k+1)),Nat.one_mul,Nat.mul_add l]
    omega

end Ternary.Shoebill
