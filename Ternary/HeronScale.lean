import Ternary.HeronLot

/-! Two binomial multipliers and the average number of tickets. -/
namespace Ternary.Heron
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover

theorem pick_linear (r : Nat) (J : List (Fin d)) (x : Fin d → Nat) :
    pick (r+1) J (fun I => total I x) = ways r (J.length-1)*total J x := by
  induction J generalizing r with
  | nil => simp [pick]
  | cons i l ih =>
    rw [pick,ih,List.length_cons, Nat.add_sub_cancel,total_cons]
    cases r with
    | zero => simp [pick,ways,total_cons,Nat.add_comm]
    | succ r =>
      have he (I : List (Fin d)) : total (i::I) x = x i + total I x := total_cons _ _ _
      simp only [he,pick_plus,pick_const,ih]
      match l with
      | [] => simp [ways]
      | j::l =>
        simp only [List.length_cons,Nat.add_sub_cancel,ways]
        grind

theorem ways_ratio (r n : Nat) :
    ways (r+1) n * (r+1) = ways r (n-1)*n := by
  have ht := pick_linear r (axes n) (fun _ => 1)
  have he := pick_eq (r+1) (no_repeat n) (f:=fun I => total I (fun _ => 1))
    (g:=fun _ => r+1) (fun I _ _ h => by rw [total_const,Nat.one_mul,h])
  rw [he,pick_const,total_const,Nat.one_mul,axes_size] at ht
  exact ht

theorem more (r n : Nat) :
    ways r (n+1) * (n+1) = ways r n * (n+1) + ways r (n+1) * r := by
  cases r with
  | zero => simp [ways]
  | succ r =>
    have he := ways_ratio r (n+1)
    rw [Nat.add_sub_cancel] at he
    rw [he,ways,Nat.add_mul]

theorem twice_ways {r d : Nat} (hd : 2*r+1 ≤ d) :
    ways r d ≤ 2*ways r (d-1) := by
  cases d with
  | zero => omega
  | succ n =>
    rw [Nat.add_sub_cancel]
    have := Nat.mul_le_mul_left (ways r (n+1)) hd
    have := more r n
    apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_succ n)
    grind

theorem picked_orders (r : Nat) (L : List (Box d)) :
    pick (r+1) (axes d) (fun I => census 1 1 (orders L I)) =
      ways r (d-1)*census 1 1 (fun p => sumI (ask L p)) := by
  rw [pick_census _ _ (orders L),←census_mul]
  apply congrArg
  funext p
  unfold orders
  rw [pick_linear,axes_size,sums]

end Ternary.Heron
