import Ternary.HaloClipCut
import Ternary.BeaconCutCoins

/-! A volume estimate for the exceptional right tail of the pair count. -/
namespace Ternary.HaloClip
open Lower Chart DawnMix EmberPattern BeaconCut
set_option maxHeartbeats 2200000
variable {d : Nat} {A M : List (Box (d+3))}

private theorem allMass (n : Nat) : mass (top n) (fun _ => 2) = 2*3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [top,mass,ih,Nat.pow_succ];omega

private theorem largeBox (L : List (Box (d+3))) :
    2^(17*d/29+1)*rare L ≤ total L (vol (top (d+3))) := by
  rw [rare,←total_scale]
  apply total_le;intro b _
  rw [top_vol,small]
  split
  · next a =>
    rw [Nat.mul_one]
    apply Nat.pow_le_pow_right (by decide)
    have step {n : Nat} (r : Box (n+1)) : pairs r.2 ≤ pairs r := by
      rw [pairs];cases r.1 <;> simp
    unfold tail at a
    have := step b;have := step b.2;have := step b.2.2
    omega
  · simp

theorem volumeRaw (h : Mixed A M) :
    2^(17*d/29+1)*(rare A + 2*rare M) ≤ 54*3^d := by
  let x := top (d+3)
  have e : total A (vol x) + 2*total M (vol x) = 2*3^(d+3) := by
    rw [←mass_tally,←mass_tally,←mass_mul,←mass_add,funext h,allMass]
  rw [Nat.pow_add] at e
  rw [Nat.mul_add,Nat.mul_left_comm _ 2 (rare M)]
  unfold x at e
  have := largeBox A;have := largeBox M
  omega

private theorem scale (q r n : Nat) (hr : r < 29)
    (h : 2^(17*q+(17*r/29+1))*n ≤ 54*3^(29*q+r)) :
    (2^46)^q*n ≤ 52*(3^29)^q*2^(29*q+r) := by
  have base : 54*3^r ≤ 52*2^r*2^(17*r/29+1) := by
    have t : ∀ i : Fin 29, 54*3^i.val ≤ 52*2^i.val*2^(17*i.val/29+1) := by decide
    exact t ⟨r,hr⟩
  rw [Nat.pow_add,Nat.pow_mul,Nat.pow_add 3,Nat.pow_mul 3] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (17*r/29+1))
  rw [Nat.pow_add 2 (29*q),Nat.pow_mul 2 29]
  have z := Nat.mul_le_mul_left ((2^29)^q) h
  have y := Nat.mul_le_mul_left ((2^29)^q * (3^29)^q) base
  rw [show ((2:Nat)^46)^q=(2^29)^q*(2^17)^q by rw [←Nat.mul_pow,←Nat.pow_add]]
  grind

theorem weightedBound (h : Mixed A M) :
    (2^46)^(d/29)*(rare A + 2*rare M) ≤ 52*(3^29)^(d/29)*2^d := by
  have f : 2^(17*(d/29)+(17*(d%29)/29+1))*(rare A + 2*rare M) ≤ 54*3^(29*(d/29)+d%29) := by
    rw [show 17*(d/29)+(17*(d%29)/29+1)=17*d/29+1 by omega,
      show 29*(d/29)+d%29=d by omega]
    exact volumeRaw h
  have t := scale (d/29) (d%29) _ (by omega) f
  rw [show 29*(d/29)+d%29=d by omega] at t
  exact t

theorem volumeBound (h : Mixed A M) :
    (2^46)^(d/29)*(rare A + rare M) ≤ 54*(3^29)^(d/29)*2^d := by
  exact Nat.le_trans (Nat.mul_le_mul_left _ (show rare A + rare M ≤ rare A + 2*rare M by omega))
    (Nat.le_trans (weightedBound h) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))

theorem decreases : (3:Nat)^29 < 2^46 := by decide

set_option exponentiation.threshold 700
set_option maxRecDepth 4000
private theorem attenuation {x y : Nat} (q : Nat) (large : 672 ≤ q) (le : y ≤ x)
    (a : 50000*54*y^672 ≤ x^672) : 50000*54*y^q ≤ x^q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  rw [Nat.pow_add,Nat.pow_add,←Nat.mul_assoc]
  exact Nat.mul_le_mul a (Nat.pow_le_pow_left le k)

theorem rareBound (h : Mixed A M) (big : 20000 ≤ d) :
    50000*(rare A + rare M) ≤ 2^d := by
  have u := attenuation (d/29) (by omega) (Nat.le_of_lt decreases) (by decide +kernel)
  have t := Nat.mul_le_mul_right (rare A+rare M) u
  have s := Nat.mul_le_mul_left 50000 (volumeBound h)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < 54 by decide)
    (Nat.pow_pos (show 0 < (3:Nat)^29 by decide) (n:=d/29)))
  grind

end Ternary.HaloClip
