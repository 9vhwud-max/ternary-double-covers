import Ternary.IbisGoalDouble

/-! Integrating integer weights over actual ternary windows. -/
namespace Ternary.TernVolt
open Cycle Lift
set_option maxHeartbeats 11480000
set_option maxRecDepth 11486

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point pair)
open IbisRegion (Set rank)
open IbisSlice (comp add)
open IbisWide (E O wt)
open IbisSettle (Win read oddStars)
open IbisWindow (windows charge cost)
open IbisFour (dim Supported)
open IbisNonzero (Live)
open IbisBound (sig)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3}
variable {X Y : Set n} {g q : Box n} {L M : List (Box n)} {w : Win n}
abbrev Field (n : Nat) := Pt n → Nat

def integral : {n : Nat} → Field n → Win n → Nat
  | 0, f, _ => f IbisWide.origin
  | _+1, f, w => match w.1 with
    | some a => integral (fun x => f (grow a x)) w.2
    | none => integral (fun x => f (grow 0 x)) w.2 +
        integral (fun x => f (grow 1 x)) w.2 +
        integral (fun x => f (grow 2 x)) w.2

theorem fixed (f : Field (n+1)) (a : Fin 3) (w : Win n) :
    integral f (some a,w)=integral (fun x => f (grow a x)) w := rfl

theorem free (f : Field (n+1)) (w : Win n) :
    integral f (none,w)=integral (fun x => f (grow 0 x)) w +
    integral (fun x => f (grow 1 x)) w + integral (fun x => f (grow 2 x)) w := rfl

end Ternary.TernVolt
