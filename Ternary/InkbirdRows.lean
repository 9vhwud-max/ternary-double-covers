import Ternary.GreenjayMeasure

/-! Restriction of a matrix with two zero margins. -/
namespace Ternary.Inkbird
open Cycle Lift
set_option maxHeartbeats 7180000
set_option maxRecDepth 7186

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord)
open Marshjay Larkjay
variable {d k : Nat}
open Greenjay

abbrev Square := Hue → Hue → Int

def Margins (Q : Square) :=
  (∀ a, total (Q a)=0) ∧ (∀ c, total (fun a => Q a c)=0)

def point (a t : Hue) : Int := if t=a then 1 else 0

theorem read_point (s : Side) (a : Hue) : dot (point a) s=(s.hit a : Int) := by
  cases s <;> rename_i u <;> revert a u <;> decide

def row (z : Weights d) (i j : Fin d) (Q : Square) (a : Hue) : Weights d :=
  put (put z j (Q a)) i (point a)

theorem install (z : Weights d) (b : Box d) (i : Fin d) (w : Hue → Int) :
    values (put z i w) b=put (values z b) i (dot w (coord b i)) := by
  funext l
  by_cases t : l=i <;> simp [t,values,put]

theorem row_value (z : Weights d) (b : Box d) {i j : Fin d} (n : i≠j)
    (Q : Square) (a : Hue) (m : Margins Q) :
    mulAll (values (row z i j Q a) b)=
      ((coord b i).hit a : Int) * (sign (coord b j)*Q a (tag (coord b j))) *
      rest i j (values z b) := by
  rw [row,install,install,two_factors _ n,read_point,Dawnfinch.select _ (m.1 a)]

def entry (Q : Square) (s t : Side) : Int :=
  sign s * sign t * Q (tag s) (tag t)

theorem two_sides (Q : Square) (m : Margins Q) (s t : Side) :
    total (fun a => (s.hit a : Int)*(sign t*Q a (tag t)))=entry Q s t := by
  have h := Dawnfinch.select (fun a => Q a (tag t)) (m.2 _) s
  unfold total entry
  unfold dot at h
  grind

end Ternary.Inkbird
