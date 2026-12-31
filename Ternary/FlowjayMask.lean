import Ternary.WavejayDichotomy

/-! Five allowed cells carry the load of the projection. -/
namespace Ternary.Flowjay
open Cycle Lift
set_option maxHeartbeats 7540000
set_option maxRecDepth 7546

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
open Wavejay (Locked forbidden)

def mask (a b x y : Hue) : Int := if x=a ↔ y=b then 1 else 0

def nine (f : Inkbird.Square) := total (fun x => total (f x))

theorem five (a b : Hue) : nine (mask a b)=5 := by revert a b; decide

theorem scale_out (f : Inkbird.Square) (p : Int) :
    nine (fun x y => p*f x y)=p*nine f := by
  simp only [nine,total,Int.mul_add]

theorem monotone (f g : Inkbird.Square)
    (t : ∀ x y, f x y≤g x y) : nine f≤nine g := by
  have m (u v : Hue → Int) (e : ∀ a, u a≤v a) : total u≤total v :=
    Int.add_le_add (Int.add_le_add (e 0) (e 1)) (e 2)
  exact m _ _ (fun a => m _ _ (t a))

theorem all_boxes (L : List (Box d)) (i j : Fin d) :
    nine (size L i j)=(L.length : Int) := by
  unfold nine
  change total (fun x => total (fun y => bucket L i j x y (fun _ => 1)))=_
  rw [Swiftjay.all]
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,Int.natCast_add]
    exact Int.add_comm _ _

end Ternary.Flowjay
