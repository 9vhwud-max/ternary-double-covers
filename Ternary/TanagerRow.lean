import Ternary.TanagerReserve

/-! A clipped loss at a blank and the rebate at the centre. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Petrel
open Hazel (shout shout_cost shout_both sumCuts)
variable {d : Nat} {B : List (Box (d+1))} {s i j : Fin (d+1)}

variable {P : List (Box d) → Nat} {b k : Nat}

def cost (P : List (Box d) → Nat) (B : List (Box (d+1))) (i : Fin (d+1)) :=
  sum3 fun v => P (restrictList B i v)

theorem Hub.blank (q : Hub B s) (is' : i≠s)
    (lo : ∀ A, Double A → C A 0=0 → b≤P A+k*(C A 1-5)) :
    3*b≤cost P B i+2*k*over B s i := by
  have x (v : Z) : C (restrictList B i v) 0=0 := by
    have := one_cut B i v; have := q.empty; have := q.off _ is'; omega
  have y (v : Z) : 3≤C (restrictList B i v) 1 := by
    have := Hazel.base_price (restrict_double q.double i v)
    have := x v; omega
  have u := Stilt.columns B i
  have e : Myrtle.first B i=fun v => C (restrictList B i v) 1 := funext (sumY B i)
  rw [e,q.lines,q.off _ is'] at u
  have d : (C (restrictList B i 0) 1-5)+(C (restrictList B i 1) 1-5)+
      (C (restrictList B i 2) 1-5)≤2*over B s i := by
    have := y 0; have := y 1; have := y 2
    simp only [sum3] at u
    rw [over,ite_eq_right is']; omega
  have g := Nat.mul_le_mul_left k d
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc k 2,Nat.mul_comm k 2] at g
  have p (v) := lo _ (restrict_double q.double i v) (x v)
  have := p 0; have := p 1; have := p 2
  simp only [cost,sum3]; omega

theorem Hub.centre (q : Hub B s)
    (hi : ∀ A, Double A → C A 0=2 → b+2*k≤P A+k*C A 1) :
    3*b+6*k≤cost P B s+2*k*over B s s := by
  have e := source_sum B s
  simp only [sum3,Harrier.src,q.empty,q.hub] at e
  have z (v) : C (restrictList B s v) 0≤2 := by
    have := one_cut B s v; have := q.empty; have := q.hub
    have := low_mod (restrict_double q.double s v); omega
  have x := z 0; have y := z 1; have w := z 2
  have l := hi _ (restrict_double q.double s 0) (by omega)
  have m := hi _ (restrict_double q.double s 1) (by omega)
  have n := hi _ (restrict_double q.double s 2) (by omega)
  have u := Stilt.columns B s
  have r : Myrtle.first B s=fun v => C (restrictList B s v) 1 := funext (sumY B s)
  rw [r,q.lines,q.hub] at u
  have t := congrArg (fun j => k*j) u
  simp only [sum3,Nat.mul_add] at t
  rw [← Nat.mul_assoc k 2,Nat.mul_comm k 2] at t
  rw [over,ite_eq_left rfl]
  simp only [cost,sum3]; omega

end Ternary.Tanager
