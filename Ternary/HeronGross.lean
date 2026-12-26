import Ternary.HeronFee

/-! The quantitative tradeoff between cover size and heavy windows. -/
namespace Ternary.Heron
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover

/-- Capped counting and the concrete loss for every fixed sample size. -/
theorem orders_due (h : Double L) (hi : I.Nodup) :
    42*census 1 1 (orders L I) ≤
      (27*census 1 1 (countAt L) + (14*I.length*3^I.length)*census 1 1 (storm L)) +
      42*census 1 1 (fails L I) := by
  have ht := invoice h 1 1 I
  have he := capped_meter h hi
  omega

theorem over_blocks (h : Double L) {r : Nat} (hd : 2*r+1 ≤ d) :
    42*(ways r (d-1)*census 1 1 (fun p => sumI (ask L p))) ≤
      ways (r+1) d *
        (27*census 1 1 (countAt L) + (14*(r+1)*3^(r+1))*census 1 1 (storm L)) +
      42*(ways r (d-1)*2^r*census 1 1 (countAt L)) := by
  have ht := pick_le (r+1) (no_repeat d) (f:= fun I => 42*census 1 1 (orders L I))
    (g:= fun I =>
      (27*census 1 1 (countAt L) + (14*(r+1)*3^(r+1))*census 1 1 (storm L)) +
      42*census 1 1 (fails L I))
    (fun I _ hi he => by rw [←he]; exact orders_due h hi)
  rw [pick_mul,picked_orders,pick_plus,pick_const,axes_size,pick_mul] at ht
  exact Nat.le_trans ht (Nat.add_le_add_left (Nat.mul_le_mul_left _ (picked_failures h hd)) _)

private theorem algebra (a b m s w d r z : Nat)
    (ha : 0<a) (hb : b*(r+1)=a*d)
    (ht : 42*(a*s)≤b*(27*m+14*(r+1)*3^(r+1)*z)+42*(a*2^r*m))
    (hw : 2*w ≤ m+2*s) :
    42*(r+1)*w ≤ (27*d+21*(r+1)*(1+2^(r+1)))*m+14*d*(r+1)*3^(r+1)*z := by
  have hu := Nat.mul_le_mul_left (r+1) ht
  have hx := Nat.mul_le_mul_left (21*(r+1)*a) hw
  have he := congrArg (fun n => n * (27*m+14*(r+1)*3^(r+1)*z)) hb
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [Nat.pow_succ 2]
  grind

def windows (d k : Nat) := 27*d+21*k*(1+2^k)
def rain (d k : Nat) := 14*d*k*3^k
def storms (L : List (Box d)) := census 1 1 (storm L)

theorem pure_count (L : List (Box d)) :
    census 1 1 (countAt L) = 2^d * L.length := by
  have hh : countAt L = fun v => total (units L v) (fun _ => 1) := by
    funext v; simp [total_const,countAt]
  rw [hh,unit_cost,←total_const L (2^d)]
  apply congrArg (total L)
  funext b
  change 1 * (2^pairs b * 2^(d-pairs b)) = _
  rw [Nat.one_mul,←Nat.pow_add,Nat.add_sub_of_le (pairs_le b)]

theorem storm_bound (h : Double L) {k : Nat} (hk : 0<k) (hd : 2*k ≤ d+1) :
    42*k*4^d ≤ windows d k * (2^d*L.length) + rain d k * storms L := by
  cases k with
  | zero => contradiction
  | succ r =>
    rw [←pure_count L]
    have hn := ways_pos (n:=d-1) (r:=r) (by omega)
    exact algebra _ _ _ _ _ _ _ _ hn (ways_ratio r d) (over_blocks h (by omega))
      (base_price h 1 1)

end Ternary.Heron
