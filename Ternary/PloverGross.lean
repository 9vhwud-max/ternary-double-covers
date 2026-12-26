import Ternary.PloverPeak

/-! Unrestricted estimate with two free integer parameters. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

def blockMass (d : Nat) := (2*(d+1))^d

theorem box_factor (d k : Nat) (hk : k≤d) :
    (2*d)^k*((d+4)+d)^(d-k) = 2^d*curve d k := by
  rw [show d+4+d=2*(d+2) by omega,Nat.mul_pow,Nat.mul_pow]
  unfold curve
  have he : 2^k*2^(d-k)=2^d := by rw [←Nat.pow_add,Nat.add_sub_of_le hk]
  calc
    _ = (2^k*2^(d-k)) * (d^k*(d+2)^(d-k)) := by grind
    _ = _ := by rw [he]

theorem mass_bound (L : List (Box d)) :
    census (d+4) d (countAt L) ≤ 3 * blockMass d * L.length := by
  have hh : countAt L = fun v => total (units L v) (fun _ => 1) := by
    funext v; simp [total_const,countAt]
  rw [hh,unit_cost,←total_const L (3*blockMass d)]
  apply total_le
  intro b _
  rw [Nat.one_mul,box_factor _ _ (pairs_le b),blockMass,Nat.mul_pow]
  have := Nat.mul_le_mul_left (2^d) (short d (pairs b) (pairs_le b))
  grind

theorem rank_bound (L : List (Box d)) :
    2*census (d+4) d (fun v => total (units L v) pairs) ≤ d * blockMass d * L.length := by
  rw [unit_cost,←total_scale,←total_const L (d*blockMass d)]
  apply total_le
  intro b _
  rw [box_factor _ _ (pairs_le b),blockMass,Nat.mul_pow]
  have := Nat.mul_le_mul_left (2^d) (slope d (pairs b) (pairs_le b))
  grind

/-- The sampling rate and the noise scale may be tuned independently. -/
theorem gross (h : Double L) (hd : 4≤d) (r : Nat) {a : Nat} (ha : 1≤a) :
    12*(2*a+1)*d*r*2^d ≤
      ((a+1)*(d+4)*r*d + 9*scale a*(d+4)*(r+d) +
        18*(2*a+1)*d*r*(2*bulk r+1))*L.length := by
  have hp := pooled r h (P:=d+4) (Q:=d) ha (by omega) (by omega) (by omega) (by omega)
  have he : (d+4+3*d)^d = 2^d * blockMass d := by
    rw [blockMass,←Nat.mul_pow]
    congr 1; omega
  rw [he] at hp
  have hm := Nat.mul_le_mul_left
    (2*fixedPrice a (d+4)*(r+d) + requestPrice a d*r*(2*bulk r+1)) (mass_bound L)
  have hk := Nat.mul_le_mul_left (rankPrice a (d+4)*r) (rank_bound L)
  apply Nat.le_of_mul_le_mul_left _
    (show 0 < 2 * blockMass d from Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
  unfold requestPrice rankPrice fixedPrice at *
  grind

end Ternary.Plover
