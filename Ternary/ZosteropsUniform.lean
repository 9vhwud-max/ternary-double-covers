import Ternary.ZosteropsGlobal

/-! Explicit finite and eventual bounds for every certified price. -/
namespace Ternary.Zosterops
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

variable {A B F : Nat}



def tune (F : Nat) := 6*F

def correction (A B F : Nat) :=
  4*(B+1) + 2*tune F + 18*A*(2*bulk (tune F)+1)

/-- Explicit finite version, uniform over all exact double covers. -/
theorem uniform_bound (h : Double L) (pr : Rate L A B F) (hf : 0<F) :
    (12*A)*2^d ≤ ((B+1)*d+correction A B F)*L.length := by
  by_cases hd : 4 ≤ d
  · have hp : 0 < tune F := Nat.mul_pos (by decide) hf
    have ht := aggregate h hd (tune F) pr
    have he : (d+4)*(tune F+d) ≤ d*(d+2*tune F+4) := by
      have := Nat.mul_le_mul_right (tune F) hd
      grind
    have hf := Nat.mul_le_mul_right (tune F*L.length) he
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0<d by omega) hp)
    rw [show 6*F=tune F from rfl] at ht
    unfold correction
    grind
  · have ht := Nat.mul_le_mul_left (12*A) (Shrike.main_bound h)
    have hv : (12*A)*(d+80) ≤ 20*((B+1)*d+correction A B F) := by
      have hb : 1 ≤ bulk (tune F) := Nat.pow_pos (by decide)
      have := Nat.mul_le_mul_left (12*A) (show d+80≤83 by omega)
      have := Nat.mul_le_mul_left (A) hb
      unfold correction
      grind
    have := Nat.mul_le_mul_right L.length hv
    grind

theorem stretch (h : Double L) {p q : Nat} (pr : Rate L A B F) (hf : 0<F) (ha : 0<A)
    (hr : p*(B+1) < q*(12*A)) (hd : p*correction A B F ≤ d) :
    p*2^d ≤ q*d*L.length := by
  have hp := Nat.mul_le_mul_left p (uniform_bound h pr hf)
  have he := Nat.mul_le_mul_right d (show p*(B+1)+1 ≤ q*(12*A) from hr)
  have hm : p*((B+1)*d+correction A B F) ≤ q*(12*A)*d := by grind
  have := Nat.mul_le_mul_right L.length hm
  have hh := ha
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0<12 by decide) hh)
  grind

end Ternary.Zosterops
