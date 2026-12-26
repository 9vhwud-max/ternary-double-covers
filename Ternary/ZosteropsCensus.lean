import Ternary.ZosteropsBlend

/-! Converting a panel price to a census estimate. -/
namespace Ternary.Zosterops
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

theorem joint (P : Nat) {Q : Nat} (hq : 0<Q) (h : Double L) {a : Nat} (ha : 1≤a)
    (hi : I.Nodup) (c : Window d) :
    demand a * panel P Q I c (meter L I) ≤
      unitPrice a * panel P Q I c (priceAt L I) + toll a * panel P Q I c (countAt L) := by
  have he := line_panel P hq h ha hi c
  have hr : (core L I c).length*panel P Q I c (countAt L) ≤
      panel P Q I c (priceAt L I) := by
    rw [←panel_mul]
    apply panel_le
    intro v hv
    rw [←core_eq L hv]
    exact rank_bill L I v
  have hm : panel P Q I c (meter L I) = panel P Q I c (useAt L (core L I c)) := by
    unfold panel
    apply congrArg
    funext v
    by_cases hv : shares I c v
    · rw [meter,core_eq L hv,useAt]
    · simp [gate,hv]
  rw [hm]
  exact Nat.le_trans he (Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) _)

theorem combined (P : Nat) {Q : Nat} (hq : 0<Q) (h : Double L) {a : Nat} (ha : 1≤a)
    (hi : I.Nodup) :
    demand a*census P Q (meter L I) ≤
      unitPrice a*census P Q (priceAt L I) + toll a*census P Q (countAt L) := by
  have ht := census_mono 1 1 (joint P hq h ha hi)
  simp only [census_mul,census_add,panels P Q hi] at ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^I.length from Nat.pow_pos (by decide))
  grind

end Ternary.Zosterops
