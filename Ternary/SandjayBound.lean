import Ternary.SandjayCount

/-! An exact five-template dichotomy when all columns vary. -/
namespace Ternary.Sandjay
open Cycle Lift
set_option maxHeartbeats 7120000
set_option maxRecDepth 7126

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay
open Rainjay
open Reedjay
variable {k : Nat}
open Juniperjay
open Skyjay
open Fawnjay
open Rosejay

theorem bulk {W : Labels d} {g : Ledger d} {e : Colors d}
    {t : Slot} {i j : Fin d} (h : Covers W g k) (r : Sparse W e)
    (q : Interaction W g e t i j) (v : Varies W) :
    5*2^d≤4*cost g := by
  have p (u : Slot) : 2^d ≤ 4*area (g u) := per_row (all_nonzero h r q v u)
  have m := five_le _ _ p
  rw [factor5] at m
  simp only [cost,five] at *
  omega

theorem alternative (W : Labels d) (g : Ledger d) (h : Covers W g k)
    (v : Varies W) : 2^d*k+k≤2*cost g ∨ 5*2^d≤4*cost g := by
  obtain ⟨e,r⟩ := Reedjay.choice W
  by_cases a : ∀ t, Flat (special e (W t)) (g t)
  · exact .inl (Juniperjay.flat W g h e a)
  obtain ⟨t,i,j,q⟩ := Juniperjay.extract W g e a
  exact .inr (bulk h r q v)

theorem variable_strict (W : Labels d) (g : Ledger d) (h : Covers W g 2)
    (v : Varies W) : 2^d<cost g := by
  have p := alternative W g h v
  have r : 0<2^d := Nat.pow_pos (by decide)
  omega

end Ternary.Sandjay
