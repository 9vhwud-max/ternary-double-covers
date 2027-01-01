import Ternary.AsphodelBothLetters

/-! If the first owner stays, the second misses the destination. -/
namespace Ternary.AsphodelBoth
open Cycle Lift
set_option maxHeartbeats 15440000
set_option maxRecDepth 15446

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
open AsphodelFuse
theorem exchanged (h : Double L) (av : tick L v k=1)
    (p : Seats L v b e) (sx : axis v k=some x)
    (both : b∈units L (child v k y)) (n : x≠y) :
    omission (axis e k)=y := by
  have mb := (in_seats p).mpr (Or.inl rfl)
  have me := (in_seats p).mpr (Or.inr rfl)
  have no := off_axis h p av
  exact three_ink (Ne.symm (skip mb (host av mb) sx)) n
    (skip both (host av mb) (child_axis ..)) (skip me (host av me) sx) (Ne.symm no)

theorem complement (h : Double L) (av : tick L v k=1)
    (p : Seats L v b e) (sx : axis v k=some x)
    (both : b∈units L (child v k y)) (n : x≠y) (u : Ink) (ne : u≠y) :
    e∈units L (child v k u) := by
  have me := (in_seats p).mpr (Or.inr rfl)
  exact carry_letter me (host av me) (by rw [exchanged h av p sx both n]; exact ne.symm)

end Ternary.AsphodelBoth
