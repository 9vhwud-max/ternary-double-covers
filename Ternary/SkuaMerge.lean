import Ternary.SkuaPoint

/-! Combine the live-line comparison with the two-walk distance bound. -/
namespace Ternary.Skua
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

theorem balance_dense {a u y m g f t w : Nat}
    (hp : (2*a+1)*y+a*(w+4*u*t) ≤ (a+1)*u*m+g+a*f)
    (hc : f ≤ (3*u+2)*t+w) (hg : 2*g ≤ 3*scale a*m) (ht : 4*t≤m) :
    2*(2*a+1)*y + 2*a*u*t ≤ 2*(a+1)*u*m + (3*scale a+a)*m := by
  have ha := Nat.mul_le_mul_left a hc
  have hb := Nat.mul_le_mul_left a ht
  grind

theorem dense (P Q : Nat) (h : Double L) {a : Nat} (ha : 1≤a)
    (hu : Uniform L I c J) (hj : J ⊆ I) (hn : J.Nodup) :
    2*(2*a+1)*panel P Q I c (useAt L J) + 2*a*J.length*panel P Q I c (storm L) ≤
    2*(a+1)*J.length*panel P Q I c (countAt L) +
      (3*scale a+a)*panel P Q I c (countAt L) := by
  have hp := panel_le P Q I c (fun v _ => pay_light h a J v)
  rw [panel_plus,panel_mul,panel_mul,panel_plus,panel_mul,panel_plus,panel_plus,
      panel_mul,panel_mul] at hp
  exact balance_dense hp (funded P Q h hn hj c)
    (distance_budget P Q ha hu hj hn) (storm_cap P Q L I c)

end Ternary.Skua
