import Ternary.HemlockGraphLinear

/-! A sum of local operators on the four-symbol window cube. -/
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
def row (P : Band (n+1)) (a : Letter) : Band n := fun w => P (a,w)

def parts (g : Gate) (P : Band (n+1)) : Band n :=
  fun w => collect g (fun a => row P a w)

def diff : {n : Nat} → Gates n → Band n → Band n
  | 0, _, _, _ => false
  | _+1, (g,D), P, (a,w) =>
    (send g a && parts g P w) ^^ diff D (row P a) w

def Closed (D : Gates n) (F : Band n) := ∀ w, diff D F w=false

theorem step (g : Gate) (D : Gates n) (P : Band (n+1)) (a : Letter) (w : Win n) :
    diff (n:=n+1) (g,D) P (a,w)=
      ((send g a && parts g P w) ^^ diff D (row P a) w) := rfl

end Ternary.HemlockTrack
