import Ternary.AsphodelTriggerSafe

/-! Require both selected lines along each ray. -/
namespace Ternary.AsphodelTrigger
open Cycle Lift
set_option maxHeartbeats 15780000
set_option maxRecDepth 15786

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open scoped Classical
open Tigerfinch Topaza AsphodelLow AsphodelTap AsphodelSignal AsphodelRead
open AsphodelAlignment AsphodelOrigin AsphodelSpill
open AsphodelClash (localized)
open AsphodelWitness AsphodelFuse
variable {g : Box d} {m : Fin d} {p q R : Nat}
structure Chosen (L : List (Box d)) (R q : Nat) (t : Ink) (z : Window d)
    (i k : Fin d) : Prop extends Entry L q t z i k where
  moving : latch L R k z=1
  opening : latch L R i (child z k t)=1

theorem supports (c : Chosen L R q t z i k) :
    slot L R z k=1 ∧ slot L R (child z k t) i=1 := by
  have hd : axis z k ≠ none := by
    intro e
    have a := c.ray.end_tick
    simp [tick,e] at a
  have hs : axis (child z k t) i ≠ none := by
    intro e
    have a := c.ray.ai
    simp [tick,e] at a
  rw [AsphodelTap.at_letter hd,AsphodelTap.at_letter hs]
  exact ⟨c.moving,c.opening⟩

end Ternary.AsphodelTrigger
