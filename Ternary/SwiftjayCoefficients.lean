import Ternary.SwiftjayCells

/-! Cellwise cancellation implies aggregate cancellation. -/
namespace Ternary.Swiftjay
open Cycle Lift
set_option maxHeartbeats 7470000
set_option maxRecDepth 7476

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

def amount (i j : Fin d) (z : Weights d) (b : Box d) :=
  sign (coord b i)*sign (coord b j)*rest i j (values z b)

def coeff (L : List (Box d)) (i j : Fin d) (x y : Hue) (z : Weights d) :=
  bucket L i j x y (amount i j z)

theorem convert {L : List (Box d)} {i j : Fin d} {x y : Hue}
    (h : Omits (cell L i j x y) i j) (t : Tariff d) (f : ∀ l, Fair (t l)) :
    ∃ z : Weights d, bucket L i j x y (weight i j t)=coeff L i j x y z := by
  obtain ⟨z,v⟩ := interpolate h t f
  refine ⟨z,restrict L i j x y _ _ ?_⟩
  intro b m
  rw [amount,v b m]
  rfl

theorem clear {L : List (Box d)} {i j : Fin d}
    (h : ∀ x y, Omits (cell L i j x y) i j)
    (w : ∀ x y z, coeff L i j x y z=0) : Vanishes L i j := by
  intro t u
  have g (x y : Hue) : bucket L i j x y (weight i j t)=0 := by
    obtain ⟨z,v⟩ := convert (h x y) t u
    exact v.trans (w x y z)
  rw [←all L i j]
  simp only [total,g,Int.add_zero]

end Ternary.Swiftjay
