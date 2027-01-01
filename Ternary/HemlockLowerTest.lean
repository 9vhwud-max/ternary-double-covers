import Ternary.HemlockLowerForce

/-! Every gate and every small extra battery still admit a nonzero boundary. -/
namespace Ternary.HemlockLower
open Cycle Lift
set_option maxHeartbeats 13200000
set_option maxRecDepth 13206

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
open HemlockTurn (level Deep)
variable {A B C : List (Win n)}
open HemlockStart (pivots)
open HemlockColors (Matches)
open TernMeasure (count)
open HemlockFixed (restrict)
open TraceLine (Pt)
open IbisSettle (read)
open IbisBound (sig)
open HemlockProject (lit)
open HemlockTheta (extra Hidden)
open HemlockLoose (Lifted)
theorem avoid (D : Gates n) (h : Double L) (b : L.length<2^n)
    (a : 2*B.length<2*2^n+extra L) :
    ∃ G w, Deep 2 G ∧ diff D G w=true ∧ Null B (diff D G) ∧
      ∀ z, diff D G z=true → Dark L z := by
  obtain ⟨C,c,_,t⟩ := gap (k:=1) D h b B
  cases C with
  | nil => rw [List.length_nil] at t; omega
  | cons w C =>
    obtain ⟨⟨F,⟨s,q,G,k,rfl⟩,v,_⟩,_⟩ := c
    exact ⟨G,w,k,v,q,s⟩

theorem sufficient (h : Double L) (a : 2*B.length<2*2^n+extra L)
    (t : ∀ G, Deep 2 G → Null B (diff D G) →
      (∀ z, diff D G z=true → Dark L z) → ∀ w, diff D G w=false) :
    2^n ≤ L.length := by
  apply Nat.le_of_not_gt
  intro b
  obtain ⟨G,w,k,v,q,s⟩ := avoid D h b a
  rw [t G k q s w] at v
  contradiction

end Ternary.HemlockLower
