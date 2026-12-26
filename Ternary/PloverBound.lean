import Ternary.PloverGross

/-! The lower bound has leading constant at least twenty-four. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

def rate (a : Nat) := 9*scale a

def offset (a : Nat) :=
  4*(a+2) + 2*rate a + 18*(2*a+1)*(2*bulk (rate a)+1)

/-- A bound with an explicit absolute correction for every positive a. -/
theorem main_bound (h : Double L) {a : Nat} (ha : 1≤a) :
    (24*a+12)*2^d ≤ ((a+2)*d+offset a)*L.length := by
  by_cases hd : 4 ≤ d
  · have hp : 0 < rate a := Nat.mul_pos (by decide) (scale_pos ha)
    have ht := gross h hd (rate a) ha
    have he : (d+4)*(rate a+d) ≤ d*(d+2*rate a+4) := by
      have := Nat.mul_le_mul_right (rate a) hd
      grind
    have hf := Nat.mul_le_mul_right (rate a*L.length) he
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0<d by omega) hp)
    rw [show 9*scale a=rate a from rfl] at ht
    unfold offset
    grind
  · have ht := Nat.mul_le_mul_left (24*a+12) (Shrike.main_bound h)
    have hv : (24*a+12)*(d+80) ≤ 20*((a+2)*d+offset a) := by
      have hr : 5*a ≤ scale a := by unfold scale; grind
      have hb : 1 ≤ bulk (rate a) := Nat.pow_pos (by decide)
      have := Nat.mul_le_mul_left (24*a+12) (show d+80≤83 by omega)
      have := Nat.mul_le_mul_left (2*a+1) hb
      unfold offset rate at *
      grind
    have := Nat.mul_le_mul_right L.length hv
    grind

/-- For every n>0, the coefficient 24−1/n works beyond this finite cutoff. -/
def cutoff (n : Nat) := (24*n-1)*offset (36*n)

theorem eventual {n : Nat} (hn : 0<n) (h : Double L) (hd : cutoff n ≤ d) :
    (24*n-1)*2^d ≤ n*d*L.length := by
  have he := main_bound h (a:=36*n) (by omega)
  have hz : (24*n-1)*((36*n+2)*d+offset (36*n)) ≤ (24*(36*n)+12)*(n*d) := by
    unfold cutoff at hd
    have hx : 24*n-1+1=24*n := by omega
    have := congrArg (fun x => x*((36*n+2)*d)) hx
    grind
  have := Nat.mul_le_mul_right L.length hz
  have := Nat.mul_le_mul_left (24*n-1) he
  apply Nat.le_of_mul_le_mul_left _ (show 0<24*(36*n)+12 by omega)
  grind

end Ternary.Plover
