import Ternary.DarkjayContrast

/-! Compare two point tests outside a fixed letter. -/
namespace Ternary.Wrenjay
open Cycle Lift
set_option maxHeartbeats 7490000
set_option maxRecDepth 7496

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

/-- An allowed cell in a locked projection constrains one exterior tag. -/
def Sees (L : List (Box d)) (i j : Fin d) (a b : Hue) (l : Fin d) (t : Hue) :=
  ∃ x y : Hue, (x=a ↔ y=b) ∧ ∀ c, cell L i j x y c → tag (coord c l)=t

def Separates (L : List (Box d)) (i j : Fin d) (a b : Hue) :=
  ∀ l, l≠i → l≠j → ∃ s t, s≠t ∧ Sees L i j a b l s ∧ Sees L i j a b l t

theorem off (s : Side) {x y : Hue} (p : x≠tag s) (q : y≠tag s) :
    dot (point x) s=dot (point y) s := by
  rw [Inkbird.read_point,Inkbird.read_point]
  cases s <;> simp [tag,Side.hit] at * <;> simp [p,q]

theorem fixed {L : List (Box d)} {i j : Fin d} {a b : Hue} {l : Fin d} {t : Hue}
    (m : ∀ c, cell L i j a b c → tag (coord c l)=t)
    (z : Weights d) {x y : Hue} (p : x≠t) (q : y≠t) :
    coeff L i j a b (put z l (point x))=coeff L i j a b (put z l (point y)) := by
  refine Swiftjay.restrict L i j a b _ _ ?_
  intro c u
  have r := m c u
  unfold amount
  rw [Inkbird.install,Inkbird.install,off _ (by rw [r];exact p) (by rw [r];exact q)]

end Ternary.Wrenjay
