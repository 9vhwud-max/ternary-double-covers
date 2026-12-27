import Ternary.ParulaChoice

namespace Ternary.Parula
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v c : Window d} {I J : List (Fin d)}
open Plover Loon
open Zosterops (orderRate rankRate fixedRate tune)
variable {U Z : Weight d} {P Q A B F : Nat} {V : Register d}

/-! Discarded panels are now subject to the same suppression. -/

section
theorem collected (r : Nat) (h : Double L) (pr : PanelRate L A B F)
    (g : Pays L V U) (s : Shadow U Z)
    (hz : 0<Q) (hq : Q≤P) (hp : P≤2*Q) :
    orderRate A Q * (coin r d d * census P Q (fun v => sumI (ask L v))) ≤
      rankRate B P * (coin r d d * census P Q (depth V)) +
        fixedRate F P * ((r+d) * (urn r d d * census P Q (Loon.mass V))) +
        orderRate A Q * (r*(5*r+d)^d*census P Q (posted V Z)) := by
  have hb := draw_le r d (no_repeat d) (fun I _ hn => invoice_price h pr g s P hz hn)
  rw [draw_plus,draw_plus,draw_mul,draw_mul,draw_const,draw_mul] at hb
  rw [←average_orders r d L,←mean_price r d V]
  have hf := Nat.mul_le_mul_left (orderRate A Q) (bound_fee L (posted V Z) r d hz hq hp)
  have ht := Nat.mul_le_mul_left (r+d) hb
  rw [axes_size] at ht
  unfold avg at *
  unfold urn
  grind

theorem paid (r : Nat) (h : Double L) (pr : PanelRate L A B F)
    (g : Pays L V U) (s : Shadow U Z)
    (hz : 0<Q) (hq : Q≤P) (hp : P≤2*Q) (hd : 0<d) :
    2*orderRate A Q*r*(P+3*Q)^d ≤
      2*rankRate B P*r*census P Q (depth V) +
      (2*fixedRate F P*(r+d) + orderRate A Q*r*(2*bulk r+1))*census P Q (Loon.mass V) +
      2*orderRate A Q*r*(2*bulk r+1)*census P Q Z := by
  have h1 := Nat.mul_le_mul_left 2 (collected r h pr g s hz hq hp)
  have h2 := Nat.mul_le_mul_left (orderRate A Q * coin r d d) (demand h (pays_shadow g s) P Q)
  have h3 := Nat.mul_le_mul_left (2*orderRate A Q*r*census P Q (posted V Z)) (expand_small r hd)
  apply Nat.le_of_mul_le_mul_left _
    (show 0 < urn r d d from Nat.pow_pos (show 0 < r+d by omega))
  unfold coin at h1 h2
  have he : census P Q (posted V Z) = census P Q (Loon.mass V)+2*census P Q Z := by
    unfold posted; rw [census_add,census_mul]
  rw [he] at h2
  have ha := Nat.mul_le_mul_left (2*orderRate A Q*r*bulk r*urn r d d) (Nat.le_of_eq he)
  grind

def priceTag (A r : Nat) := 12*A*(2*bulk r+1)

theorem flat_bill (h : Double L) (pr : PanelRate L A B F) (g : Pays L V U)
    (s : Shadow U Z) (hf : 0<F) (hd : 0<d) :
    12*A*4^d ≤ 2*B*census 1 1 (depth V) +
      (d+flat A (tune F))*census 1 1 (Loon.mass V) +
        priceTag A (tune F)*census 1 1 Z := by
  have hp := paid (tune F) h pr g s (P:=1) (Q:=1) (by decide) (by decide) (by decide) hd
  have hm := Nat.mul_le_mul_right ((tune F+d)*census 1 1 (Loon.mass V))
    (show 2*F≤tune F by unfold tune; omega)
  apply Nat.le_of_mul_le_mul_left _ (positive hf)
  unfold orderRate rankRate fixedRate at hp
  rw [show 1+3*1=4 by decide] at hp
  unfold flat priceTag
  grind
end

end Ternary.Parula
