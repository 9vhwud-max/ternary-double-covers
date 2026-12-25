import Ternary.MartinLinear

/-! A single vertex ledger for either size of the unit star. -/
namespace Ternary.Martin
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

variable {A : List (Box 9)} {x y : Fin 9} {z : Fin 9 → Z} {π : Fin 9 → Fin 9}
def request (A : List (Box 9)) (x y : Fin 9) :=
  8*degree A heavy y+degree A two y+2*slice (credit A) y+8*base x y

def return9 (A : List (Box 9)) (x y : Fin 9) :=
  8+7*degree A red y+2*slice (due A) y+
    (4*degree A heavy x+2*degree A unit x+4*degree A two x)*base x y

theorem linear (A : List (Box 9)) (x : Fin 9) :
    2*(degree A two x*degree A heavy x)+4*(degree A unit x*degree A Magpie.four x)+
      4*(degree A Magpie.four x*(degree A heavy x-1)) ≤ 2*slice (due A) x := by
  have g := treatment A x
  rw [Nat.mul_assoc 2 (degree A unit x),Nat.mul_assoc 2 (degree A Magpie.four x)] at g
  omega

theorem leaf (H : Hub A x z) (F : Routing A x π) (e : y≠x) :
    (request A x y+two (Xij A x y)≤return9 A x y+2*unit (Xij A x y)) ∧
    (request A x y+4*unit (Xij A x y)+2*two (Xij A x y)+1≤
      return9 A x y+degree A heavy y+degree A two y) := by
  have l := lines H F y
  rw [base,ite_eq_right e] at l
  have t := total_degree A y
  obtain ⟨m,v⟩ := neighbour H e
  have q := base_calc (red_cap A y).1 (by omega) (by omega) m v
  have w := linear A y
  rw [request,return9,credit_all,base,ite_eq_right e,Nat.mul_zero,Nat.mul_zero,
      Xij_symm A x y,←unit_count H e]
  rw [Xij_symm A x y] at q
  omega

theorem reduce_centre (A : List (Box 9)) (x : Fin 9) :
    (degree A unit x≤2 →
      request A x x+2*degree A unit x ≤ return9 A x x+4+degree A two x) ∧
    (3≤degree A unit x →
      request A x x+2*degree A unit x+3*degree A two x ≤
        return9 A x x+2*(degree A unit x*degree A two x)) := by
  have l := linear A x
  have h := (red_cap A x).1
  rw [request,return9,credit_all,base,ite_eq_left rfl,Nat.mul_one,Nat.mul_one]
  constructor
  · intro t
    have a := Nat.mul_le_mul_right (degree A two x) t
    have d : degree A Magpie.four x=0 ∨
        degree A heavy x-1≤degree A Magpie.four x*(degree A heavy x-1) := by
      by_cases p : degree A Magpie.four x=0
      · exact .inl p
      exact .inr (Nat.le_mul_of_pos_left _ (by omega))
    omega
  intro t
  have := Nat.mul_le_mul_right (degree A Magpie.four x) t
  omega

end Ternary.Martin
