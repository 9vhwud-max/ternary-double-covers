import Ternary.GlassjayLinear

/-! Convert invariance of point tests to dependence only on their mass. -/
namespace Ternary.Glassjay
open Cycle Lift
set_option maxHeartbeats 7500000
set_option maxRecDepth 7506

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

theorem expand (L : List (Box d)) {i j l : Fin d} (p : l≠i) (q : l≠j)
    (a b : Hue) (z : Weights d) (w : Hue → Int) :
    coeff L i j a b (put z l w)=
      total (fun t => w t*coeff L i j a b (put z l (point t))) := by
  induction L with
  | nil => simp [total,coeff,bucket]
  | cons c L ih =>
    let u := fun t => if spot i j c=(a,b) then amount i j (put z l (point t)) c else 0
    let v := fun t => coeff L i j a b (put z l (point t))
    have s := joined w u v (fun t => coeff (c::L) i j a b (put z l (point t)))
      (fun _ => rfl)
    rw [s]
    change (if spot i j c=(a,b) then amount i j (put z l w) c else 0)+
      coeff L i j a b (put z l w)=_
    rw [ih]
    have e : (if spot i j c=(a,b) then amount i j (put z l w) c else 0)=
        total (fun t => w t*u t) := by
      by_cases m : spot i j c=(a,b)
      · simpa only [u,ite_eq_left m] using one_box c p q z w
      simp [u,m,total]
    rw [e]

theorem replace {L : List (Box d)} (h : ∀ t, tally L t=k)
    {i j : Fin d} (r : i≠j) {a b : Hue} (s : Lock L i j a b)
    (e : Separates L i j a b) {l : Fin d} (p : l≠i) (q : l≠j)
    (z : Weights d) (w : Hue → Int) :
    coeff L i j a b (put z l w)=total w*coeff L i j a b (put z l (point 0)) := by
  rw [expand L p q]
  simp only [total,line h r s e p q z 1 0,line h r s e p q z 2 0,Int.add_mul]

end Ternary.Glassjay
