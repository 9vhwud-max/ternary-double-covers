import Ternary.ZosteropsPanel

/-! Cancel the heavy terms after paying the full rebate. -/
namespace Ternary.Zosterops
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine


def demand (a : Nat) := 37070*a+18444
def unitPrice (a : Nat) := 18525*a+18444
def toll (a : Nat) := 30000*scale a

/-- The sparse estimate also pays for the dense estimate's uses of a
heavy point. Only the residual needs the line comparison. -/
theorem blend {a u y m g f t w : Nat}
    (hs : 182*y+13290*f ≤ (81*u+1092)*m+(58314*u)*t)
    (hd : (2*a+1)*y+a*(w+4*u*t) ≤ (a+1)*u*m+g+a*f)
    (hc : f ≤ (3*u+2)*t+w) (hg : 2*g ≤ 3*scale a*m) (ht : 4*t≤m) :
    demand a*y ≤ unitPrice a*(u*m) + toll a*m := by
  have hx : 5*a ≤ scale a := by unfold scale; grind
  have hn := Nat.mul_le_mul_right m hx
  have he := Nat.mul_le_mul_left a hs
  have hb := Nat.mul_le_mul_left 18444 hd
  have hj := Nat.mul_le_mul_left (5154*a) hc
  have hh := Nat.mul_le_mul_left a ht
  unfold demand unitPrice toll
  grind

theorem line_panel (P : Nat) {Q : Nat} (hq : 0<Q) (h : Double L) {a : Nat} (ha : 1≤a)
    (hi : I.Nodup) (c : Window d) :
    demand a * panel P Q I c (useAt L (core L I c)) ≤
      unitPrice a * ((core L I c).length*panel P Q I c (countAt L)) +
        toll a * panel P Q I c (countAt L) := by
  let J := core L I c
  have hj := core_sub L I c
  have hn := core_nodup L hi c
  have hp := panel_le P Q I c (fun v _ => Skua.pay_light h a J v)
  rw [panel_plus,panel_mul,panel_mul,panel_plus,panel_mul,panel_plus,panel_plus,
      panel_mul,panel_mul] at hp
  exact blend (panel_sparse h P hq hi c) hp (Skua.funded P Q h hn hj c)
    (distance_budget P Q ha (all_pair L I c) hj hn) (Skua.storm_cap P Q L I c)

end Ternary.Zosterops
