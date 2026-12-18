import Ternary.Dual
import Ternary.Layers
import Ternary.LayerCharge
import Ternary.Numbers

/-! A layer certificate implies a genuine lower bound with no
hypotheses on the profile, distinctness, or the form of the cover. -/
namespace Ternary
open Lower Chart

theorem Chart.Certificate.sound {d target : Nat} (s : Certificate d target)
    {L : List (Box d)} (h : Double L) : target ≤ L.length := by
  have hb := Nat.le_trans (layer_charge h s.F) (s.toMajorant.bound_all h)
  rw [layer_total (fun t => 60*s.F t), layer_units] at hb
  have cap := total_le L
    (fun b => s.a*2^pairs b + 2^pairs b*costWeight (d-pairs b) (s.K (pairs b)) 0)
    (fun _ => s.cap) (fun b _ => by
      rw [Nat.mul_comm s.a, ← Nat.mul_add]
      exact s.boxCap _ (pairs_le b))
  rw [total_plus, total_scale, volume h, total_const] at cap
  have ht := Nat.lt_of_lt_of_le s.strict
    (Nat.le_trans (Nat.add_le_add_left hb _) cap)
  apply Nat.le_of_not_lt
  intro hn
  exact Nat.not_le_of_lt ht (by
    rw [Nat.mul_comm s.cap]
    exact Nat.mul_le_mul_right _ (by omega))

/-- The unrounded score, for use with other linear inequalities. -/
theorem Chart.layer_sum {d : Nat} {L : List (Box d)} (h : Double L) (f m : List Nat) :
    allWeight d (fun t => 60*coeff f t) 0 ≤ total L (fun b => costs d 0 f m (pairs b)) := by
  let s := majorant d f m
  have hb := Nat.le_trans (layer_charge h s.F) (s.bound_all h)
  rw [layer_total (fun t => 60*s.F t), layer_units] at hb
  simp only [costs, Nat.zero_add]
  exact hb

theorem six {L : List (Box 6)} (h : Double L) : 69 ≤ L.length := cert6.sound h

theorem seven {L : List (Box 7)} (h : Double L) : 129 ≤ L.length := cert7.sound h

theorem eight {L : List (Box 8)} (h : Double L) : 241 ≤ L.length := cert8.sound h

/-- Strict form of the conjecture for dimensions one through seven. -/
theorem through_seven {d : Nat} (hd : 1 ≤ d) (hu : d ≤ 7)
    {L : List (Box d)} (h : Double L) : 2^d < L.length := by
  have cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert1.sound h
  · exact Nat.lt_of_lt_of_le (by decide : 2^2 < 6) (cert2.sound h)
  · exact Nat.lt_of_lt_of_le (by decide : 2^3 < 11) (cert3.sound h)
  · exact Nat.lt_of_lt_of_le (by decide : 2^4 < 20) (cert4.sound h)
  · exact Nat.lt_of_lt_of_le (by decide : 2^5 < 37) (cert5.sound h)
  · exact Nat.lt_of_lt_of_le (by decide : 2^6 < 69) (six h)
  · exact seven h

end Ternary
