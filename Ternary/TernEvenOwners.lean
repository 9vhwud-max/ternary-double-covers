import Ternary.TernEvenDisagree

/-! Pointwise interpretation in the two-color and signed problems. -/
namespace Ternary.TernEven
open Cycle Lift
set_option maxHeartbeats 11610000
set_option maxRecDepth 11616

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
open TernVolt (Field integral)
open TernWave (wave coeff)
open TernShift (level height Paired Dark Visible)
open IbisWhole (shade)
open TernTest (pairs)
open TernLabel (pattern)
open TernOdd (ink minus neg)
variable {R : List (Box n)}
theorem ordinary (h : Double L) (t : L.Perm (M++R)) (x : Pt n) :
    defect L M false x=false ↔ tally M (point x)=1 ∧ tally R (point x)=1 := by
  have u := TraceStar.transfer h t (point x)
  rw [tally,List.map_append,List.sum_append] at u
  change (!decide (tally M (point x)%2=1))=false ↔ _
  rw [Bool.not_eq_false',decide_eq_true_iff]
  unfold tally
  omega

theorem signed (L M : List (Box n)) (x : Pt n) :
    defect L M true x=false ↔ (minus L x+tally M (point x))%2=0 := by
  change (decide (minus L x%2=1) ^^ decide (tally M (point x)%2=1))=false ↔ _
  rw [show ∀ a b : Bool, ((a ^^ b)=false) ↔ a=b by decide]
  by_cases p : minus L x%2=1 <;> by_cases q : tally M (point x)%2=1 <;>
    simp [p,q] <;> omega

end Ternary.TernEven
