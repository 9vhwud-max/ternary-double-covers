import Ternary.SkuaMerge

/-! A single panel price combining sparse and dense costs. -/
namespace Ternary.Skua
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

def demand (a : Nat) := 116982*a+58400
def unitPrice (a : Nat) := 58481*a+58400
def toll (a : Nat) := 100000*scale a

theorem blend {a u y m t : Nat}
    (hs : 182*y ≤ (81*u+1092)*m+(58400*u)*t)
    (hd : 2*(2*a+1)*y + 2*a*u*t ≤ 2*(a+1)*u*m + (3*scale a+a)*m) :
    demand a*y ≤ unitPrice a*(u*m) + toll a*m := by
  have hx : 5*a ≤ scale a := by unfold scale; grind
  have hn := Nat.mul_le_mul_right m hx
  have he := Nat.mul_le_mul_left (2*a) hs
  have hb := Nat.mul_le_mul_left 58400 hd
  unfold demand unitPrice toll
  grind

theorem joint (P : Nat) {Q : Nat} (hq : 0<Q) (h : Double L) {a : Nat} (ha : 1≤a)
    (hi : I.Nodup) (c : Window d) :
    demand a * panel P Q I c (meter L I) ≤
      unitPrice a * panel P Q I c (priceAt L I) + toll a * panel P Q I c (countAt L) := by
  have he := blend (sparse h P hq hi c)
    (dense P Q h ha (all_pair L I c) (core_sub L I c) (core_nodup L hi c))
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

end Ternary.Skua
