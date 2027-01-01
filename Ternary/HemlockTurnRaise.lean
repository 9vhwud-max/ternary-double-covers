import Ternary.HemlockTurnDepth

/-! Increasing star depth while lifting two channels. -/
namespace Ternary.HemlockTurn
open Cycle Lift
set_option maxHeartbeats 13110000
set_option maxRecDepth 13116

open IbisSettle (Win)
open IbisWindow (windows front push)
open TraceList (Linear Null Free Total reduceAt)
open TernShift (Paired Dark)
open SkylitInside (total)
variable {n : Nat}
open HemlockGraph (Letter Band Gate Gates pay send collect)
variable {g : Gate} {D : Gates n} {F G H K : Band n}
variable {P Q : Band (n+1)} {w : Win n} {a : Letter} {L : List (Box n)}
open HemlockTrack (row parts diff Closed)
open HemlockSplit (form left right)
open HemlockPeak (vac)
variable {k : Nat}
theorem lift (g : Gate) (p : Deep k F) (h : Deep (k+1) H) (r : Deep (k+1) K) :
    Deep (k+1) (form g (vac n) H K F) := by
  have t (i : Fin 3) (w : Win n) (e : level w < k+1) :
      HemlockSplit.band g (vac n) H K i w=false := by
    rcases (show ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 by decide) i with rfl|rfl|rfl
    · rfl
    · change ((g.l && false) ^^ H w)=false
      simp [h w e]
    change ((g.r && false) ^^ K w)=false
    simp [r w e]
  rintro ⟨a,w⟩ e
  cases a with
  | some i => exact t i w e
  | none =>
    change level w+1<k+1 at e
    have u : level w<k := by omega
    have v : level w<k+1 := by omega
    simp only [form,t _ w v,p w u,pay]
    simp

end Ternary.HemlockTurn
