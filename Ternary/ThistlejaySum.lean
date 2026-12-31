import Ternary.NightjayThreshold

/-! Sums over all four choices on each coordinate. -/
namespace Ternary.Thistlejay
open Cycle Lift
set_option maxHeartbeats 6970000
set_option maxRecDepth 6976

open Rustywing (Hue)
open Amberwing Dawnfinch Emberjay
variable {d k : Nat}
open Treejay
open Nightsun
open Firelark
open Nightjay

def over : {n : Nat} → (Chart n → Nat) → Nat
  | 0,f => f ()
  | _+1,f =>
    over (fun x => f (none,x)) + over (fun x => f (some 0,x)) +
    over (fun x => f (some 1,x)) + over (fun x => f (some 2,x))

theorem together (f g : Chart d → Nat) :
    over (fun r => f r+g r) = over f+over g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [over,ih]
    omega

theorem scale_out (c : Nat) (f : Chart d → Nat) :
    over (fun r => c*f r) = c*over f := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [over,ih,Nat.mul_add]

theorem no_cost : over (n:=d) (fun _ => 0) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [over,ih,Nat.add_zero]

theorem order (f g : Chart d → Nat) (h : ∀ r, f r≤g r) : over f≤over g := by
  induction d with
  | zero => exact h ()
  | succ d ih =>
    rw [over,over]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (ih _ _ (fun x => h (none,x))) (ih _ _ (fun x => h (some 0,x))))
      (ih _ _ (fun x => h (some 1,x)))) (ih _ _ (fun x => h (some 2,x)))

theorem actual (A : Chart d) (b : Box d) :
    over (n:=d) (fun r => product up A r b) = 3^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [over]
    simp only [product,scale_out,ih]
    have t := price A.1 b.1
    rw [←Nat.add_mul,←Nat.add_mul,←Nat.add_mul,t,Nat.pow_succ,Nat.mul_comm]

end Ternary.Thistlejay
