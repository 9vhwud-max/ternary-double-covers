import Ternary.MerlinTop

/-! A directed column budget for every double cover, with a one-way edge refinement. -/
namespace Ternary.Osprey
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


open Finch

theorem panel_total (h : Double L) (ik : i≠k) :
    18 ≤ C L 0+2*Xi L i+2*Xi L k+4*Xij L i k+2*sumI (fun j => panel L i j k) := by
  have r (w : Z) : 6 ≤ sum3 (fun v => points L i k v w)+
      2*sum3 (fun v => sumI (fun j => spend L i j k v w)) := by
    have := point_or_row h ik 0 w; have := point_or_row h ik 1 w
    have := point_or_row h ik 2 w; simp only [sum3]; omega
  rw [← points_mass L ik]
  have x := r 0; have y := r 1; have z := r 2
  simp only [panel,sum3,sumI_add] at x y z ⊢; omega

theorem column_mass (L : List (Box d)) (D : Distinct i j k) (w : Z) :
    sum3 (fun v => row L i k j v w) = Y L k j w+2*loadAt L i j k w := by
  have z (x : Box d) (p : line j x ≠ 0) : wide x i = 0 := by
    have := wide2 x D.1
    unfold line at p; split at p <;> omega
  simp only [incidence L D,sum3_add,packet_mass]
  congr 1
  simp only [face_flip (i:=i) (k:=k)]
  rw [face_sum L (line j) k i w 0 z,
    face_sum L (pair j k) k i w 0 (fun _ => pair_out D.1.symm D.2.1.symm D.2.2),
    Nat.one_mul,Nat.one_mul]
  unfold freqAt; rw [← total_plus]
  apply same; intro b _
  change line j b * touch b k w + pair j k b * touch b k w =
    (if k=j then 0 else if pairs b = wide b k + 1 then touch b k w * wide b j else 0)
  rw [ite_eq_right D.2.2.symm]
  have := wide2 b D.2.2
  rcases wide_bit b k with p|p <;> rcases wide_bit b j with q|q <;>
    simp [line,pair,p,q] <;> grind

theorem panel_column (h : Double L) (D : Distinct i j k) :
    panel L i j k ≤ Xij L i j + 2*count L i j k + sum3 (fun w => Y L k j w/3) := by
  have r (w : Z) : sum3 (fun v => spend L i j k v w) ≤ loadAt L i j k w+Y L k j w/3 := by
    have t := column_mass L D w
    have := spend_cost h D 0 w; have := spend_cost h D 1 w
    have := spend_cost h D 2 w
    simp only [sum3] at t ⊢; omega
  rw [← load_sum L D]
  have := r 0; have := r 1; have := r 2
  simp only [panel,sum3] at *; omega

theorem reverse_cap (H : Hub L s o) (A : Aim L s j k) (hk : k ≠ s)
    (m : Xij L j k = 3) (w : Z) : Y L k j w ≤ 2 := by
  have e := H.rest j A.blank
  have t := Y_cap L k j A.ne.symm w
  rw [e,Xij_symm L k j,m] at t
  apply Nat.le_of_not_lt; intro u
  have := both_cost H.double H.noPoints A.ne e (H.rest k hk) A.odd ⟨w,by omega⟩
  omega

theorem reverse_panel (H : Hub L s o) (D : Distinct i j k)
    (A : Aim L s j k) (hk : k ≠ s) (m : Xij L j k = 3) :
    panel L i j k ≤ Xij L i j + 2*count L i j k := by
  have h := panel_column H.double D
  have := reverse_cap H A hk m 0; have := reverse_cap H A hk m 1
  have := reverse_cap H A hk m 2
  simp only [sum3] at h; omega

end Ternary.Osprey
