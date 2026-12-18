import Ternary.Slice
import Ternary.Four

/-! Add the sum of the lower-dimensional inequalities to a layer score.
The volume correction on the right is subtracted from both sides. -/
namespace Ternary
open Lower Chart

theorem Chart.recursive_bound {d b target : Nat}
    (prev : ∀ L : List (Box d), Double L → b ≤ L.length)
    (f m : List Nat) (c a cap : Nat)
    (hcost : ∀ k : Fin (d+2),
      costs (d+1) 0 f m k.val + c*(d+1+k.val) ≤ cap + a*2^k.val)
    (hstrict : (target-1)*cap + a*(2*3^(d+1)) <
      allWeight (d+1) (fun t => 60*coeff f t) 0 + c*(3*(d+1)*b))
    {L : List (Box (d+1))} (h : Double L) : target ≤ L.length := by
  have hs := lift_cost (fun _ => 1) b (fun A hA => by
    rw [total_const, Nat.one_mul]; exact prev A hA) L h
  have hc := total_le L
      (fun x => costs (d+1) 0 f m (pairs x) + c*((d+1-pairs x)*1+2*pairs x*1))
      (fun x => cap+a*2^pairs x) (fun x _ => by
    have hk := pairs_le x
    rw [show (d+1-pairs x)*1+2*pairs x*1 = d+1+pairs x by omega]
    exact hcost ⟨pairs x, by omega⟩)
  rw [total_plus, total_scale] at hc
  conv at hc => rhs; rw [total_plus, total_const, total_scale, volume h]
  have hb := Nat.lt_of_lt_of_le hstrict
    (Nat.le_trans (Nat.add_le_add (layer_sum h f m) (Nat.mul_le_mul_left c hs)) hc)
  apply Nat.le_of_not_lt
  intro hn
  apply Nat.not_le_of_lt hb
  rw [Nat.mul_comm cap]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

theorem from_four (prev : ∀ L : List (Box 4), Double L → 21 ≤ L.length)
    {L : List (Box 5)} (h : Double L) : 39 ≤ L.length :=
  recursive_bound prev [0,0,0,6,20,7] [0,0,15,50] 2400 150 19200
    (by decide +kernel) (by decide +kernel) h

theorem from_five (prev : ∀ L : List (Box 5), Double L → 39 ≤ L.length)
    {L : List (Box 6)} (h : Double L) : 72 ≤ L.length :=
  recursive_bound prev [0,0,0,20,42,128,66] [0,0,25,105,320] 19200 600 192000
    (by decide +kernel) (by decide +kernel) h

theorem from_six (prev : ∀ L : List (Box 6), Double L → 72 ≤ L.length)
    {L : List (Box 7)} (h : Double L) : 133 ≤ L.length :=
  recursive_bound prev [0,0,0,48,108,216,508,900] [0,0,60,135,540,1270] 115200 1800 1382400
    (by decide +kernel) (by decide +kernel) h

theorem from_seven (prev : ∀ L : List (Box 7), Double L → 133 ≤ L.length)
    {L : List (Box 8)} (h : Double L) : 248 ≤ L.length :=
  recursive_bound prev [0,0,0,225,492,900,2034,3028,16652] [0,0,225,615,1125,5085,7570]
    1267200 9900 17740800 (by decide +kernel) (by decide +kernel) h

theorem five_lb {L : List (Box 5)} (h : Double L) : 39 ≤ L.length :=
  from_four (fun _ => four) h

theorem six_lb {L : List (Box 6)} (h : Double L) : 72 ≤ L.length :=
  from_five (fun _ => five_lb) h

theorem seven_lb {L : List (Box 7)} (h : Double L) : 133 ≤ L.length :=
  from_six (fun _ => six_lb) h

theorem eight_lb {L : List (Box 8)} (h : Double L) : 248 ≤ L.length :=
  from_seven (fun _ => seven_lb) h

end Ternary
