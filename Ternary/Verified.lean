import Ternary.Exclusion
import Ternary.Five
import Ternary.Integral

/-! Verified four-dimensional classification and its consequences. -/
namespace Ternary
open Lower Chart

theorem five_exact : Realized 5 41 ∧ ∀ L : List (Box 5), Double L → 41 ≤ L.length :=
  cut_five_exact four_cut

theorem six_verified {L : List (Box 6)} (h : Double L) : 76 ≤ L.length :=
  cut_to_six four_cut h

theorem seven_verified {L : List (Box 7)} (h : Double L) : 141 ≤ L.length :=
  integral_seven h

theorem eight_verified {L : List (Box 8)} (h : Double L) : 262 ≤ L.length :=
  recursive_bound (b := 141) (fun _ => seven_verified)
    [0,0,0,0,48,60,162,254,1276] [0,0,0,60,75,405,635]
    115200 1800 1497600 (by decide +kernel) (by decide +kernel) h

theorem nine_verified {L : List (Box 9)} (h : Double L) : 488 ≤ L.length :=
  recursive_bound (b := 262) (fun _ => eight_verified)
    [0,0,0,0,4500,5520,11580,29988,25838,380246] [0,0,0,4500,6900,14475,74970,64595]
    25344000 198000 380160000 (by decide +kernel) (by decide +kernel) h

/-- The ten-dimensional certificate counts ordered restrictions to dimension eight. -/
theorem ten_verified {L : List (Box 10)} (h : Double L) : 914 ≤ L.length := by
  let g (k : Nat) := (9-k)*1 + 2*k*1
  let w (k : Nat) := (10-k)*g k + 2*k*g (k-1)
  have h9 (A : List (Box 9)) (hA : Double A) :
      7074 ≤ total A (fun x => g (pairs x)) :=
    lift_cost (fun _ => 1) 262 (fun M hM => by
      rw [total_const, Nat.one_mul]; exact eight_verified hM) A hA
  have hw : 212220 ≤ total L (fun x => w (pairs x)) := lift_cost g 7074 h9 L h
  let f := [0,0,0,0,14850,13500,37920,41760,106074,137480,2621748]
  let m := [0,0,0,12375,13500,47400,52200,265185,343700]
  have hp : ∀ k : Fin 11,
      costs 10 0 f m k.val + 6336000*w k.val ≤ 1622016000 + 841500*2^k.val :=
    by decide +kernel
  have hc := total_le L
    (fun x => costs 10 0 f m (pairs x) + 6336000*w (pairs x))
    (fun x => 1622016000 + 841500*2^pairs x)
    (fun x _ => hp ⟨pairs x, Nat.lt_succ_of_le (pairs_le x)⟩)
  rw [total_plus, total_scale] at hc
  conv at hc => rhs; rw [total_plus, total_const, total_scale, volume h]
  have hstrict : 913*1622016000 + 841500*(2*3^10) <
      allWeight 10 (fun t => 60*coeff f t) 0 + 6336000*212220 := by decide +kernel
  have hb := Nat.lt_of_lt_of_le hstrict
    (Nat.le_trans (Nat.add_le_add (layer_sum h f m) (Nat.mul_le_mul_left _ hw)) hc)
  omega

theorem through_eight_verified {d : Nat} (hd : 1 ≤ d) (hu : d ≤ 8)
    {L : List (Box d)} (h : Double L) : 2^d < L.length :=
  through_eight four_cut hd hu h

end Ternary
