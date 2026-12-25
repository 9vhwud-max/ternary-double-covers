import Ternary.FinchPoints

/-! Floor each middle direction separately, including at occupied edges and without a stem assumption. -/
namespace Ternary.Finch
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis hiding degree
variable {f : Fin d → Fin d}

open Wagtail


open Magpie

def spend (L : List (Box d)) (i j k : Fin d) (v w : Z) :=
  if points L i k v w=0 then row L i k j v w%2 else 0

def panel (L : List (Box d)) (i j k : Fin d) :=
  sum3 (fun w => sum3 (fun v => spend L i j k v w))

theorem point_or_row (h : Double L) (ik : i≠k) (v w : Z) :
    2 ≤ points L i k v w+2*sumI (fun j => spend L i j k v w) := by
  by_cases z : points L i k v w=0
  · have t := row_odd h ik v w z
    rw [sum_residue] at t
    simp only [spend,z,ite_true]; omega
  have := point_even h ik v w; omega

theorem spend_cost (h : Double L) (D : Distinct i j k) (v w : Z) :
    3*spend L i j k v w ≤ row L i k j v w := by
  unfold spend; split
  · next z =>
      by_cases t : row L i k j v w%2=1
      · have := row_large h D z t; omega
      omega
  · omega

def allowance (L : List (Box d)) (i j k : Fin d) :=
  if i≠j ∧ i≠k ∧ j≠k then
    (Xi L j + 2*Xij L i j + 2*Xij L j k + 4*count L i j k)/3
  else 0

theorem panel_bound (h : Double L) (ik : i≠k) (j : Fin d) :
    panel L i j k ≤ allowance L i j k := by
  unfold allowance
  split
  · next D =>
      have r (w : Z) :
          3*sum3 (fun v => spend L i j k v w) ≤ sum3 (fun v => row L i k j v w) := by
        have := spend_cost h D 0 w; have := spend_cost h D 1 w
        have := spend_cost h D 2 w; simp only [sum3]; omega
      rw [← row_mass L D]
      have := r 0; have := r 1; have := r 2
      unfold panel; simp only [sum3] at *; omega
  · next t =>
      have y : j=i ∨ j=k := by grind
      simp [panel,spend,sum3,row_self L i k j _ _ y]

theorem pair_budget (h : Double L) (ik : i≠k) :
    18 ≤ C L 0+2*Xi L i+2*Xi L k+4*Xij L i k+2*sumI (fun j => allowance L i j k) := by
  have r (w : Z) : 6 ≤ sum3 (fun v => points L i k v w)+
      2*sum3 (fun v => sumI (fun j => spend L i j k v w)) := by
    have := point_or_row h ik 0 w; have := point_or_row h ik 1 w
    have := point_or_row h ik 2 w; simp only [sum3]; omega
  have e := sumI_mono (panel_bound h ik)
  rw [← points_mass L ik]
  have x := r 0; have y := r 1; have z := r 2
  simp only [panel,sum3,sumI_add] at e x y z ⊢; omega

end Ternary.Finch
