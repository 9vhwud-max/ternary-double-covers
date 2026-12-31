import Ternary.WindjayTicket

/-! Realize a mixed difference using signed exterior letters. -/
namespace Ternary.Windjay
open Cycle Lift
set_option maxHeartbeats 7200000
set_option maxRecDepth 7206

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord)
open Marshjay Larkjay
variable {d k : Nat}
open Greenjay
open Inkbird (Square Margins)
open Amberjay

open Fernjay

theorem rectangle (a b c r z : Int) :
    a*c*z-b*c*z-(a*r*z-b*r*z)=(a-b)*(c-r)*z := by grind

theorem mixed (e : Colors d) (b : Box d) (x : Bits d) {i j : Fin d} (n : i≠j) :
    bend (ticket e b) i j x=
      4*(onTag (e i) (coord b i)*onTag (e j) (coord b j)*rest i j (factors e b x)) := by
  simp only [bend,slope,cell e b x n]
  rw [rectangle,Amberjay.change,Amberjay.change]
  grind

theorem represent {L : List (Box d)} {e : Colors d} {i j : Fin d}
    {Q : Square} (m : Tests L e i j Q) (b : Box d) (k : b∈L) :
    Inkbird.entry Q (coord b i) (coord b j)=
      onTag (e i) (coord b i)*onTag (e j) (coord b j) := by
  rw [Inkbird.entry,m.2 b k]
  by_cases u : tag (coord b i)=e i <;> by_cases v : tag (coord b j)=e j <;>
    simp [onTag,mark,u,v]

def biased (e g : Colors d) (x : Bits d) : Weights d :=
  fun l => Amberjay.extend (e l) (g l) (x l)

theorem lift_cell (e g : Colors d) (b : Box d) (x : Bits d) {i j : Fin d}
    (p : ∀ l, l≠i → tag (coord b i)=e i → tag (coord b l)≠g l) :
    onTag (e i) (coord b i)*onTag (e j) (coord b j)*rest i j (factors e b x)=
    onTag (e i) (coord b i)*onTag (e j) (coord b j)*rest i j (values (biased e g x) b) := by
  by_cases u : tag (coord b i)=e i
  · apply congrArg (fun t : Int => onTag (e i) (coord b i)*onTag (e j) (coord b j)*t)
    apply rest_eq
    intro l a _
    exact (signed_use _ _ _ _ (p l a u)).symm
  simp [onTag,u]

end Ternary.Windjay
