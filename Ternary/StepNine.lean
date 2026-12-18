import Ternary.StepCharge
import Ternary.Exclusion

/-! From the nonlinear endpoint prices to explicit integer bounds. -/
namespace Ternary
open Lower Chart

def Chart.Step.budget (d : Nat) (F : Nat → Nat) (k : Nat) :=
  2^k * costWeight (d-k) (fun t => 25200*F t + F (t+1)*Step.score k) 0

theorem step_bound {d b target : Nat}
    (prev : ∀ L : List (Box d), Double L → b ≤ L.length)
    (f : List Nat) (c a cap : Nat)
    (hcost : ∀ k : Fin (d+2),
      Step.budget (d+1) (coeff f) k.val + c*(d+1+k.val) ≤ cap + a*2^k.val)
    (hstrict : (target-1)*cap + a*(2*3^(d+1)) <
      allWeight (d+1) (fun t => 50400*coeff f t) 0 + c*(3*(d+1)*b))
    {L : List (Box (d+1))} (h : Double L) : target ≤ L.length := by
  have hs := lift_cost (fun _ => 1) b (fun A hA => by
    rw [total_const, Nat.one_mul]; exact prev A hA) L h
  have hc := total_le L
      (fun x => Step.budget (d+1) (coeff f) (pairs x) + c*((d+1-pairs x)*1+2*pairs x*1))
      (fun x => cap+a*2^pairs x) (fun x _ => by
    have hk := pairs_le x
    rw [show (d+1-pairs x)*1+2*pairs x*1 = d+1+pairs x by omega]
    exact hcost ⟨pairs x, by omega⟩)
  rw [total_plus, total_scale] at hc
  conv at hc => rhs; rw [total_plus, total_const, total_scale, volume h]
  have hb := Nat.lt_of_lt_of_le hstrict
    (Nat.le_trans (Nat.add_le_add (Step.layer (coeff f) h) (Nat.mul_le_mul_left c hs)) hc)
  apply Nat.le_of_not_lt
  intro hn
  apply Nat.not_le_of_lt hb
  rw [Nat.mul_comm cap]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

theorem step_seven {L : List (Box 7)} (h : Double L) : 141 ≤ L.length :=
  step_bound (b := 76) (fun _ => cut_to_six four_cut)
    [0,0,0,45,90,234,439] 87091200 1360800 1045094400
    (by decide +kernel) (by decide +kernel) h

theorem step_eight {L : List (Box 8)} (h : Double L) : 262 ≤ L.length :=
  step_bound (b := 141) (fun _ => step_seven)
    [0,0,0,0,5,5,21,25] 9676800 151200 125798400
    (by decide +kernel) (by decide +kernel) h

theorem step_nine {L : List (Box 9)} (h : Double L) : 489 ≤ L.length :=
  step_bound (b := 262) (fun _ => step_eight)
    [0,0,0,0,462,517,1188,4037,1218] 2128896000 16632000 31933440000
    (by decide +kernel) (by decide +kernel) h

theorem step_ten {L : List (Box 10)} (h : Double L) : 916 ≤ L.length :=
  step_bound (b := 489) (fun _ => step_nine)
    [0,0,0,0,630,714,1785,1911,11584] 6773760000 26460000 115153920000
    (by decide +kernel) (by decide +kernel) h

theorem step_eleven {L : List (Box 11)} (h : Double L) : 1723 ≤ L.length :=
  step_bound (b := 916) (fun _ => step_ten)
    [0,0,0,0,10000,10250,29700,32675,51750,339178] 241920000000 472500000 4596480000000
    (by decide +kernel) (by decide +kernel) h

end Ternary
