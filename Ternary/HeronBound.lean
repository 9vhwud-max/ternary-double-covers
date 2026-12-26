import Ternary.HeronGross

/-! Explicit logarithmic gain under a sparsity hypothesis and its converse. -/
namespace Ternary.Heron
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover

def threshold (t k : Nat) := t*(21*k*(1+2^k))
def factorH (t k : Nat) := t*(14*k*3^k)

theorem size_of_threshold {t k : Nat} (ht : 0<t) (hd : threshold t k ≤ d) : 2*k ≤ d+1 := by
  have hh : 21*k ≤ threshold t k := by
    unfold threshold
    have := Nat.mul_le_mul_right (21*k*(1+2^k)) ht
    grind
  omega

theorem square (d : Nat) : 4^d = 2^d*2^d := Nat.mul_pow 2 2 _

/-- A logarithmic improvement when every window has at most two marks. -/
theorem capped (h : Double L) (hc : ∀ v, countAt L v ≤ 2)
    {k : Nat} (hk : 0<k) (hd : 2*k ≤ d+1) :
    42*k*2^d ≤ windows d k * L.length := by
  have hs : storms L=0 := by
    have hz : storm L = fun _ => 0 := by
      funext v
      simp [storm,show ¬4≤countAt L v from by have := hc v;omega]
    rw [storms,hz,census_const,Nat.zero_mul]
  have hh := storm_bound h hk hd
  rw [hs,square] at hh
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^d from Nat.pow_pos (by decide))
  grind

theorem scarce (h : Double L) {k t : Nat} (hk : 0<k) (ht : 0<t) (hd : threshold t k ≤ d)
    (hf : factorH t k * storms L ≤ 2^d * L.length) :
    42*t*k*2^d ≤ (27*t+2)*d*L.length := by
  have hh := Nat.mul_le_mul_left t (storm_bound h hk (size_of_threshold ht hd))
  rw [square] at hh
  have he := Nat.mul_le_mul_right (2^d*L.length) hd
  have hu := Nat.mul_le_mul_left d hf
  unfold threshold at he
  unfold factorH at hu
  unfold windows rain at hh
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^d from Nat.pow_pos (by decide))
  grind

/-- A bounded leading coefficient requires many different heavy windows. -/
theorem unavoidable (h : Double L) {C : Nat} (hc : 0<C) (hd : threshold 1 C ≤ d)
    (hm : d*L.length ≤ C*2^d) :
    4^d ≤ d*3^C * storms L := by
  have hh := storm_bound h hc (size_of_threshold (by decide) hd)
  have he := Nat.mul_le_mul_right (2^d*L.length) hd
  have hu := Nat.mul_le_mul_left (2^d) hm
  rw [square] at hh ⊢
  unfold windows rain at hh
  unfold threshold at he
  apply Nat.le_of_mul_le_mul_left _ (show 0<14*C by omega)
  grind

end Ternary.Heron
