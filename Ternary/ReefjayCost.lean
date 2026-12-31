import Ternary.ReefjayMass

/-! Bound one coefficient by its cell count. -/
namespace Ternary.Reefjay
open Cycle Lift
set_option maxHeartbeats 7520000
set_option maxRecDepth 7526

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord MatrixAt)
open Larkjay (put self other same twice swap)
open Greenjay (Weights values mulAll rest rest_eq)
open Reedfin (Tariff outside weight Vanishes)
open Tanglejay (Fair)
variable {d k : Nat}
open Scarletjay (Omits interpolate missing)
open Swiftjay (spot cell bucket amount coeff)
open Darkjay (Lock contrast)
open Inkbird (point)
open Wrenjay (Sees Separates line)
open Glassjay (take_out)
open Nightfinch (origin volume normalize)

def size (L : List (Box d)) (i j : Fin d) (x y : Hue) :=
  bucket L i j x y (fun _ => 1)

theorem between (s t : Side) : -1≤sign s*sign t ∧ sign s*sign t≤1 := by
  cases s <;> cases t <;> decide +revert

theorem bound (L : List (Box d)) (i j : Fin d) (x y : Hue) (f : Box d → Int)
    (h : ∀ b, cell L i j x y b → -1≤f b ∧ f b≤1) :
    -size L i j x y≤bucket L i j x y f ∧ bucket L i j x y f≤size L i j x y := by
  induction L with
  | nil => exact ⟨Int.le_refl _,Int.le_refl _⟩
  | cons b L ih =>
    have t := ih fun c p => h c ⟨List.mem_cons_of_mem _ p.1,p.2⟩
    simp only [size,bucket,List.map_cons,List.sum_cons] at t ⊢
    by_cases e : spot i j b=(x,y)
    · have m := h b ⟨by simp,e⟩
      simp only [ite_eq_left e]
      omega
    simp only [ite_eq_right e,Int.zero_add]
    exact t

theorem binary {L : List (Box d)} {i j : Fin d} {x y : Hue}
    (p : Omits (cell L i j x y) i j) :
    ∃ g : Fin d → Hue, -size L i j x y≤coeff L i j x y (halves g) ∧
      coeff L i j x y (halves g)≤size L i j x y := by
  obtain ⟨g,h⟩ := missing p
  refine ⟨g,bound L i j x y _ ?_⟩
  intro b m
  rw [amount,one _ _ _ g (fun l u v => h l u v b m),Int.mul_one]
  exact between _ _

end Ternary.Reefjay
