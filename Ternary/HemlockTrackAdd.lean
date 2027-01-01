import Ternary.HemlockTrackWindow

/-! Binary additivity of the window differential. -/
namespace Ternary.HemlockTrack
open Cycle Lift
set_option maxHeartbeats 13060000
set_option maxRecDepth 13066

open IbisSettle (Win)
open IbisWindow (windows front push)
open TraceList (Linear Null Free Total reduceAt)
open TernShift (Paired Dark)
open SkylitInside (total)
variable {n : Nat}
open HemlockGraph (Letter Band Gate Gates pay send collect)
variable {g : Gate} {D : Gates n} {F G H K : Band n}
variable {P Q : Band (n+1)} {w : Win n} {a : Letter} {L : List (Box n)}
theorem add (D : Gates n) (F G : Band n) (w : Win n) :
    diff D (fun x => F x ^^ G x) w = (diff D F w ^^ diff D G w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨g,D⟩ := D
    obtain ⟨a,w⟩ := w
    have p : parts g (fun x => F x ^^ G x) w = (parts g F w ^^ parts g G w) :=
      HemlockGraph.distribute g (fun b => F (b,w)) (fun b => G (b,w))
    rw [step,step,step,p]
    have q := ih D (row F a) (row G a) w
    change diff D (row (fun x => F x ^^ G x) a) w = _ at q
    rw [q]
    exact (show ∀ a b c d t : Bool, ((t && (a ^^ b)) ^^ (c ^^ d)) =
      ((t && a) ^^ c ^^ ((t && b) ^^ d)) by decide) _ _ _ _ _

theorem zero (D : Gates n) (w : Win n) : diff D (fun _ => false) w=false := by
  have p := add D (fun _ => false) (fun _ => false) w
  simpa using p

theorem linear (D : Gates n) : Linear (Closed D) := by
  intro F G h t w
  rw [add,h w,t w]; rfl

end Ternary.HemlockTrack
