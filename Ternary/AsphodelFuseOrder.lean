import Ternary.AsphodelWitnessTags

/-! Either ordering of the two seats provides the same test. -/
namespace Ternary.AsphodelFuse
open Cycle Lift
set_option maxHeartbeats 15430000
set_option maxRecDepth 15436

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
/-- The second slot is tracked as an occurrence, not chosen by the value of a tag. -/
def Seats (L : List (Box d)) (v : Window d) (b e : Box d) : Prop :=
  units L v=[b,e] ∨ units L v=[e,b]

theorem in_seats (p : Seats L v b e) {g : Box d} : g∈units L v ↔ g=b ∨ g=e := by
  rcases p with p|p <;> simp [p,or_comm]

theorem off_axis (h : Double L) (p : Seats L v b e) (s : tick L v i=1) :
    omission (axis b i)≠omission (axis e i) := by
  rcases p with p|p
  · exact two_omissions h s p
  exact Ne.symm (two_omissions h s p)

end Ternary.AsphodelFuse
