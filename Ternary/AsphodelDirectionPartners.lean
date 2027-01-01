import Ternary.AsphodelDirectionApart

/-! Both owners may be read in either order. -/
namespace Ternary.AsphodelDirection
open Cycle Lift
set_option maxHeartbeats 16580000
set_option maxRecDepth 16586

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop

open AsphodelWitness AsphodelFuse
open AsphodelLoom
open AsphodelWeft
open AsphodelPulse
open AsphodelEvenness
open AsphodelTrit
open AsphodelBoard AsphodelBoth
open AsphodelLetter
theorem take_two (g : Upright L) (p : On L v i) :
    ∃ b e, Seats L v b e := by
  obtain ⟨b,e,a⟩ := two_slots (s:=units L v) (On.full g p)
  exact ⟨b,e,.inl a⟩

theorem take_mate (g : Upright L) (p : On L v i) (m : b∈units L v) :
    ∃ e, Seats L v b e := mate _ (On.full g p) m

theorem tag_neq (g : Upright L) (p : On L v i) {b e : Box d}
    (m : b∈units L v) (n : e∈units L v) (ne : b≠e) :
    omission (axis b i)≠omission (axis e i) := by
  obtain ⟨a,sa⟩ := take_mate g p m
  rcases (in_seats sa).mp n with h|h
  · exact (ne h.symm).elim
  subst e
  exact apart g p sa

end Ternary.AsphodelDirection
