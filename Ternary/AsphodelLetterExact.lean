import Ternary.AsphodelLetterPine

/-! The reverse implication. -/
namespace Ternary.AsphodelLetter
open Cycle Lift
set_option maxHeartbeats 16570000
set_option maxRecDepth 16576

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
theorem from_live (g : Upright L) (p : live L v i=1) : On L v i := by
  obtain ⟨c,a,hc,hz,ho,rfl⟩ := parent p
  refine ⟨by simp [child_axis],?_⟩
  have m (u : Ink) : countAt L (child c i u)=2 := by
    have e : live L (child c i u) i=1 := by rw [live_child L c i hc u,hz];simp [ho]
    exact Nat.le_antisymm (g.ceiling _) (endpoint_nonzero g.exactTwo e)
  have y : countAt L (put c i none)=0 := by rw [← hc,put_back,countAt,hz];rfl
  apply (unchanged L c i (some a)).mpr
  simp [oddRow,across4,y,sum3,m]

end Ternary.AsphodelLetter
