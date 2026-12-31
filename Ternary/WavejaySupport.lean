import Ternary.ReefjayCost

/-! The five allowed cells of a synchronized projection. -/
namespace Ternary.Wavejay
open Cycle Lift
set_option maxHeartbeats 7530000
set_option maxRecDepth 7536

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
open Reefjay (halves size binary)

structure Locked (L : List (Box d)) (i j : Fin d) (a b : Hue) : Prop where
  sync : Lock L i j a b
  diff : Separates L i j a b
  gap : ∀ x y, Omits (cell L i j x y) i j

theorem forbidden {L : List (Box d)} {i j : Fin d} {a b x y : Hue}
    (s : Lock L i j a b) (n : ¬(x=a ↔ y=b)) (f : Box d → Int) :
    bucket L i j x y f=0 := by
  have h : bucket L i j x y f=bucket L i j x y (fun _ => 0) := by
    apply Swiftjay.restrict
    rintro c ⟨u,e⟩
    simp only [spot,Prod.mk.injEq] at e
    exact (n (by rw [←e.1,←e.2];exact s c u)).elim
  rw [h]
  simp [bucket]
  clear s h
  induction L with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons,List.sum_cons,ih]; rfl

theorem sign_choice {L : List (Box d)} (h : ∀ t, tally L t=k)
    {i j : Fin d} (r : i≠j) {a b : Hue} (s : Lock L i j a b)
    {x y : Hue} (w : x=a ↔ y=b) (z : Weights d) :
    coeff L i j x y z=coeff L i j a b z ∨
      coeff L i j x y z= -coeff L i j a b z := by
  by_cases p : x=a
  · rw [p,w.mp p]
    exact Or.inl rfl
  have m := contrast h r s p (fun t => p (w.mpr t)) z
  exact Or.inr (by omega)

end Ternary.Wavejay
