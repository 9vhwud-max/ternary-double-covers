import Ternary.WrenjayOutside

/-! Distinct monochromatic cells force independence of one exterior letter. -/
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

theorem constant_off {L : List (Box d)} (h : ∀ t, tally L t=k)
    {i j : Fin d} (r : i≠j) {a b : Hue} (s : Lock L i j a b)
    {l : Fin d} {t : Hue} (e : Sees L i j a b l t) (z : Weights d)
    (x y : Hue) (p : x≠t) (q : y≠t) :
    coeff L i j a b (put z l (point x))=coeff L i j a b (put z l (point y)) := by
  obtain ⟨u,v,w,m⟩ := e
  have f := fixed m z p q
  by_cases n : u=a
  · have j := w.mp n
    rw [n,j] at f
    exact f
  have y' : v≠b := fun a => n (w.mpr a)
  have c := contrast h r s n y' (put z l (point x))
  have d' := contrast h r s n y' (put z l (point y))
  omega

theorem line {L : List (Box d)} (h : ∀ t, tally L t=k)
    {i j : Fin d} (r : i≠j) {a b : Hue} (s : Lock L i j a b)
    (e : Separates L i j a b) {l : Fin d} (p : l≠i) (q : l≠j)
    (z : Weights d) (x y : Hue) :
    coeff L i j a b (put z l (point x))=coeff L i j a b (put z l (point y)) := by
  obtain ⟨u,v,t,m,n⟩ := e l p q
  exact Rosejay.force (fun w => coeff L i j a b (put z l (point w))) u v t
    (constant_off h r s m z) (constant_off h r s n z) x y

end Ternary.Wrenjay
