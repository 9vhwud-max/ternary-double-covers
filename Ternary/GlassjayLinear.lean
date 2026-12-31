import Ternary.WrenjayForce

/-! Multilinearity of exterior products on one axis. -/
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

theorem take_out (v : Fin d → Int) {i j l : Fin d} (p : l≠i) (q : l≠j) (x : Int) :
    rest i j (put v l x)=x*rest i j (put v l 1) := by
  unfold rest
  rw [swap v q,swap _ p,swap v q 1,swap _ p 1,Greenjay.insert_factor]

theorem one_box (c : Box d) {i j l : Fin d} (p : l≠i) (q : l≠j)
    (z : Weights d) (w : Hue → Int) :
    amount i j (put z l w) c=
      total (fun t => w t*amount i j (put z l (point t)) c) := by
  let r := sign (coord c i)*sign (coord c j)*rest i j (put (values z c) l 1)
  have t (v : Hue → Int) : amount i j (put z l v) c=dot v (coord c l)*r := by
    rw [amount,Inkbird.install,take_out _ p q]
    unfold r
    rw [Int.mul_left_comm]
  simp only [total,t,Inkbird.read_point]
  simp only [dot,Int.add_mul,Int.mul_assoc]

theorem joined (w : Hue → Int) (f g : Hue → Int)
    (v : Hue → Int) (t : ∀ a, v a=f a+g a) :
    total (fun a => w a*v a)=total (fun a => w a*f a)+total (fun a => w a*g a) := by
  simp only [t,Int.mul_add,total]
  omega

end Ternary.Glassjay
