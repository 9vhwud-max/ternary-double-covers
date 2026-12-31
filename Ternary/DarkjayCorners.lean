import Ternary.SwiftjayCoefficients

/-! A signed square supported on a synchronized cell and one opposite cell. -/
namespace Ternary.Darkjay
open Cycle Lift
set_option maxHeartbeats 7480000
set_option maxRecDepth 7486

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

def Lock (L : List (Box d)) (i j : Fin d) (a b : Hue) :=
  ∀ c∈L, tag (coord c i)=a ↔ tag (coord c j)=b

def edge (a x t : Hue) : Int :=
  (if t=a then 1 else 0)-(if t=x then 1 else 0)

theorem edge_zero (a x : Hue) : total (edge a x)=0 := by revert a x; decide

def square (a b x y : Hue) : Inkbird.Square :=
  fun u v => edge a x u*edge b y v

theorem centered (a b x y : Hue) : Inkbird.Margins (square a b x y) := by
  constructor
  · intro r
    have h := edge_zero b y
    unfold total at h
    unfold total square
    rw [←Int.mul_add,←Int.mul_add,h,Int.mul_zero]
  intro c
  have h := edge_zero a x
  unfold total at h
  unfold total square
  rw [←Int.add_mul,←Int.add_mul,h,Int.zero_mul]

theorem seen {a b x y u v : Hue} (m : x≠a) (n : y≠b) (t : u=a ↔ v=b) :
    square a b x y u v=
      (if (u,v)=(a,b) then 1 else 0)+(if (u,v)=(x,y) then 1 else 0) := by
  by_cases h : u=a
  · have p := t.mp h
    simp [h,p,square,edge,Ne.symm m,Ne.symm n]
  have p : v≠b := fun w => h (t.mpr w)
  by_cases e : u=x <;> by_cases f : v=y <;> simp [square,edge,h,p,e,f,m,n]

end Ternary.Darkjay
