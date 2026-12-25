import Ternary.DunlinLoss

/-! Obstructions on actual sections of a hypothetical cover of size 511. -/
namespace Ternary.Dunlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
open Wigeon

open Falcon

open Hazel (sumCuts cut_add cut_mul)
variable {L : List (Box 9)}

theorem burden (h : Double L) :
    11277 ≤ 14*dep L+sumCuts shortage L := by
  have r : 3*9*313 ≤ sumCuts (fun B => dep B+shortage B) L :=
    Hazel.cut_ge h (fun _ _ => by unfold shortage; omega)
  rw [cut_add] at r
  have := variance h
  have := moment_floor h
  omega

theorem obstruction (h : Double L) (k : L.length≤511) :
    7+14*(W L-7371) ≤ sumCuts shortage L ∧
    476+952*(W L-7371) ≤ sumCuts (sumCuts (sumCuts loss)) L ∧
    119+238*(W L-7371) ≤ sumCuts (sumCuts (sumCuts hits)) L := by
  have r := burden h
  have s := ticks at9 h
  have m := sections (d:=8) (m:=273) (fun _ g => Wigeon.lower8 g) h
  have t : sumCuts (fun B => 68*shortage B) L ≤ sumCuts (sumCuts (sumCuts loss)) L :=
    integrate h (fun _ hv => budget hv)
  have u : sumCuts (fun B => 17*shortage B) L ≤ sumCuts (sumCuts (sumCuts hits)) L :=
    integrate h (fun _ hv => occurrences hv)
  rw [cut_mul] at t u
  omega

theorem sparse (h : Double L)
    (k : sumCuts (sumCuts (sumCuts hits)) L ≤ 118) : 512 ≤ L.length := by
  apply Nat.le_of_not_lt; intro bad
  have := obstruction h (by omega)
  omega

theorem uniform (k : ∀ B : List (Box 6), Double B → ¬rare B)
    (h : Double L) : 512 ≤ L.length := by
  have c (B : List (Box 7)) (g : Double B) : sumCuts hits B = 0 := by
    have : sumCuts hits B=sumCuts (fun _ => 0) B := by
      apply integrate_eq g; intro H hh
      have s := k H hh
      rw [← low_iff hh] at s
      exact ite_eq_right s
    rw [this,constant,Nat.mul_zero]
  have d (B : List (Box 8)) (g : Double B) : sumCuts (sumCuts hits) B = 0 := by
    have : sumCuts (sumCuts hits) B=sumCuts (fun _ => 0) B := integrate_eq g c
    rw [this,constant,Nat.mul_zero]
  apply sparse h
  have : sumCuts (sumCuts (sumCuts hits)) L=sumCuts (fun _ => 0) L := integrate_eq h d
  rw [this,constant,Nat.mul_zero]
  decide

end Ternary.Dunlin
