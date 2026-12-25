import Ternary.RailMod

/-! A demand of 54 on each triple of coordinates. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

def tray (L : List (Box d)) (F : Box d → Nat) (i j k : Fin d) :=
  sum3 (fun x => sum3 (fun y => sum3 (cells L F i j k x y)))

theorem sum3pair (a b : Z → Nat) (m : Nat) :
    sum3 (fun x => a x + m*b x) = sum3 a+m*sum3 b := by
  simp only [sum3,Nat.mul_add]; omega

theorem tray_formula (L : List (Box d)) (F : Box d → Nat) (i j k : Fin d) :
    tray L F i j k =
      total L (fun b => F b * (1+wide b i) * (1+wide b j) * (1+wide b k)) := by
  have g (b : Box d) (l : Fin d) : sum3 (touch b l)=1+wide b l := side_mass (axis b l)
  have e (x y) : sum3 (cells L F i j k x y) =
      total L (fun b => F b*touch b i x*touch b j y*(1+wide b k)) := by
    unfold cells face tap; rw [sum3tot]
    apply same; intro b _
    simp only [←g,sum3,Nat.mul_add]
  have f (x) : sum3 (fun y => sum3 (cells L F i j k x y)) =
      total L (fun b => F b*touch b i x*(1+wide b j)*(1+wide b k)) := by
    simp only [e]; rw [sum3tot]
    apply same; intro b _
    rw [←g b j]
    simp only [sum3,Nat.mul_add,Nat.add_mul]; omega
  unfold tray; simp only [f]
  rw [sum3tot]
  apply same; intro b _
  rw [←g b i]
  simp only [sum3,Nat.mul_add,Nat.add_mul]; omega

theorem triple_price (h : Double L) (a : Distinct i j k) :
    54 ≤ tray L (planar i j k) i j k+2*ink L (residual i j k) i j k := by
  let x := cells L (planar i j k) i j k
  let y := cells L (residual i j k) i j k
  have t (v w u : Z) : 2≤x v w u+2*(y v w u%2) := by
    have := triple_mod h a v w u
    unfold x y; omega
  have r (v w : Z) : 6 ≤ sum3 (x v w)+2*sum3 (fun u => y v w u%2) := by
    have := t v w 0; have := t v w 1; have := t v w 2
    simp only [sum3]; omega
  have s (v : Z) : 18 ≤ sum3 (fun w => sum3 (x v w))+
      2*sum3 (fun w => sum3 (fun u => y v w u%2)) := by
    rw [←sum3pair]
    have m := sum_mono _ _ (r v)
    exact m
  rw [ink_expr]; unfold tray
  rw [←sum3pair]
  exact sum_mono _ _ s

end Ternary.Rail
