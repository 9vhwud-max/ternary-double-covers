import Ternary.SkuaGlobal

/-! A strict asymptotic improvement on the coefficient twenty-four. -/
namespace Ternary.Skua
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

def tune (a : Nat) := 6*toll a

def correction (a : Nat) :=
  4*(unitPrice a+1) + 2*tune a + 18*demand a*(2*bulk (tune a)+1)

/-- Explicit finite version, uniform over all exact double covers. -/
theorem uniform_bound (h : Double L) {a : Nat} (ha : 1≤a) :
    (12*demand a)*2^d ≤ ((unitPrice a+1)*d+correction a)*L.length := by
  by_cases hd : 4 ≤ d
  · have hp : 0 < tune a := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (scale_pos ha))
    have ht := aggregate h hd (tune a) ha
    have he : (d+4)*(tune a+d) ≤ d*(d+2*tune a+4) := by
      have := Nat.mul_le_mul_right (tune a) hd
      grind
    have hf := Nat.mul_le_mul_right (tune a*L.length) he
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0<d by omega) hp)
    rw [show 6*toll a=tune a from rfl] at ht
    unfold correction
    grind
  · have ht := Nat.mul_le_mul_left (12*demand a) (Shrike.main_bound h)
    have hv : (12*demand a)*(d+80) ≤ 20*((unitPrice a+1)*d+correction a) := by
      have hb : 1 ≤ bulk (tune a) := Nat.pow_pos (by decide)
      have := Nat.mul_le_mul_left (12*demand a) (show d+80≤83 by omega)
      have := Nat.mul_le_mul_left (demand a) hb
      unfold correction
      grind
    have := Nat.mul_le_mul_right L.length hv
    grind

theorem stretch (h : Double L) {a p q : Nat} (ha : 1≤a)
    (hr : p*(unitPrice a+1) < q*(12*demand a)) (hd : p*correction a ≤ d) :
    p*2^d ≤ q*d*L.length := by
  have hp := Nat.mul_le_mul_left p (uniform_bound h ha)
  have he := Nat.mul_le_mul_right d (show p*(unitPrice a+1)+1 ≤ q*(12*demand a) from hr)
  have hm : p*((unitPrice a+1)*d+correction a) ≤ q*(12*demand a)*d := by grind
  have := Nat.mul_le_mul_right L.length hm
  have hh : 0 < demand a := by unfold demand; omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0<12 by decide) hh)
  grind

/-- The coefficient 6001/250 is strictly larger than 24. -/
theorem advance (h : Double L) (hd : 6001*correction 200000 ≤ d) :
    6001*2^d ≤ 250*d*L.length :=
  stretch h (a:=200000) (by decide) (by decide) hd

end Ternary.Skua
