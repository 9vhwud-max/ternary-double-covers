import Ternary.AsphodelTraceReturn

/-! Two repeated donors overfill the opposite row. -/
namespace Ternary.AsphodelDonor
open Cycle Lift
set_option maxHeartbeats 15520000
set_option maxRecDepth 15526

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
open AsphodelFuse
open AsphodelBoth
variable {g : Box d} {m n p q : Ink}
open AsphodelOther
open AsphodelSplit
open AsphodelSquare
open AsphodelOwners
open AsphodelPassage
open AsphodelCircuit
open AsphodelTrace
/-- The third trit has to give one of the other two sites a third occurrence. -/
theorem no_stack (P : Ink → Window d) (hv : ∀ u, axis (P u) j=some u)
    (step : ∀ r s, child (P r) j s=P s)
    (cap : ∀ r, countAt L (P r)≤2)
    (fill : ∀ r, ∃ b∈units L (P r), isPair (axis b j)=1)
    (uy : u≠y) (ne : f≠g) (pf : isPair (axis f j)=1) (pg : isPair (axis g j)=1)
    (fu : f∈units L (P u)) (fy : f∈units L (P y))
    (gu : g∈units L (P u)) (gy : g∈units L (P y)) : False := by
  obtain ⟨r,ru,ry⟩ := last_ink uy
  obtain ⟨b,hb,bj⟩ := fill r
  have nf := third_missing P hv pf fu fy uy ru.symm ry.symm hb
  have ng := third_missing P hv pg gu gy uy ru.symm ry.symm hb
  rcases side_return P step uy bj hb with a|a
  · exact three (cap u) fu gu a ne nf ng
  exact three (cap y) fy gy a ne nf ng

end Ternary.AsphodelDonor
