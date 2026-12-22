import Ternary.GaleTieCut
import Ternary.BeaconCutCoins

/-! A volume estimate for the exceptional right tail of the pair count. -/
namespace Ternary.GaleTie
open Lower Chart DawnMix EmberPattern BeaconCut
set_option maxHeartbeats 2200000
variable {d : Nat} {A M : List (Box (d+3))}

private theorem allMass (n : Nat) : mass (top n) (fun _ => 2) = 2*3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [top,mass,ih,Nat.pow_succ];omega

private theorem largeBox (L : List (Box (d+3))) :
    2^(3*d/5+1)*rare L ≤ total L (vol (top (d+3))) := by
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
    2^(3*d/5+1)*(rare A + 2*rare M) ≤ 54*3^d := by
  let x := top (d+3)
  have e : total A (vol x) + 2*total M (vol x) = 2*3^(d+3) := by
    rw [←mass_tally,←mass_tally,←mass_mul,←mass_add,funext h,allMass]
  rw [Nat.pow_add] at e
  rw [Nat.mul_add,Nat.mul_left_comm _ 2 (rare M)]
  unfold x at e
  have := largeBox A;have := largeBox M
  omega

private theorem scale (q r n : Nat) (hr : r < 5)
    (h : 2^(3*q+(3*r/5+1))*n ≤ 54*3^(5*q+r)) :
    256^q*n ≤ 46*243^q*2^(5*q+r) := by
  have base : 54*3^r ≤ 46*2^r*2^(3*r/5+1) := by
    have t : ∀ i : Fin 5, 54*3^i.val ≤ 46*2^i.val*2^(3*i.val/5+1) := by decide
    exact t ⟨r,hr⟩
  rw [Nat.pow_add,Nat.pow_mul,Nat.pow_add 3,Nat.pow_mul 3] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (3*r/5+1))
  rw [Nat.pow_add 2 (5*q),Nat.pow_mul 2 5]
  have z := Nat.mul_le_mul_left ((2^5)^q) h
  have y := Nat.mul_le_mul_left ((2^5)^q * (3^5)^q) base
  rw [show (256:Nat)^q=(2^5)^q*(2^3)^q by rw [←Nat.mul_pow],
    show (243:Nat) = 3^5 by rfl]
  grind

theorem volumeBound (h : Mixed A M) :
    256^(d/5)*(rare A + rare M) ≤ 46*243^(d/5)*2^d := by
  have f : 2^(3*(d/5)+(3*(d%5)/5+1))*(rare A + rare M) ≤ 54*3^(5*(d/5)+d%5) := by
    rw [show 3*(d/5)+(3*(d%5)/5+1)=3*d/5+1 by omega,
      show 5*(d/5)+d%5=d by omega]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (volumeRaw h)
  have t := scale (d/5) (d%5) _ (by omega) f
  rw [show 5*(d/5)+d%5=d by omega] at t
  exact t

end Ternary.GaleTie
