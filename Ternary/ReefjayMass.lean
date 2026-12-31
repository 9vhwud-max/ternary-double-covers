import Ternary.NightfinchNormalize

/-! The mass of a binary sampling product. -/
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

def halves (g : Fin d → Hue) : Weights d := fun l => Amberjay.skip (g l)

theorem twos (d : Nat) : mulAll (n:=d) (fun _ => 2)=((2^d : Nat) : Int) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [mulAll,Nat.pow_succ,Int.natCast_mul,Int.mul_comm]
    exact congrArg (fun n : Int => n*2) ih

theorem scale {i j : Fin d} (n : i≠j) (g : Fin d → Hue) :
    4*volume i j (halves g)=((2^d : Nat) : Int) := by
  have h := Greenjay.two_factors (fun _ => 2) n 2 2
  have p (l : Fin d) : put (fun _ => (2:Int)) l 2=fun _ => 2 := same _ l
  rw [p,p,twos] at h
  simp only [volume,halves,Amberjay.skip_total]
  exact h.symm

theorem one (i j : Fin d) (b : Box d) (g : Fin d → Hue)
    (p : ∀ l, l≠i → l≠j → tag (coord b l)≠g l) :
    rest i j (values (halves g) b)=1 := by
  have t : rest i j (values (halves g) b)=rest i j (fun _ => 1) := by
    apply rest_eq
    intro l u v
    have w := p l u v
    rw [values,halves,Amberjay.skip_use]
    simp only [Amberjay.price,ite_eq_right w,Int.natCast_one]
  have e (l : Fin d) : put (fun _ => (1:Int)) l 1=fun _ => 1 := same _ l
  rw [t,rest,e,e,Nightfinch.ones]

end Ternary.Reefjay
