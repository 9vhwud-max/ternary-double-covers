import Ternary.TernWireRows

/-! Paying simultaneously for every chosen visible probe. -/
namespace Ternary.TernWire
open Cycle Lift
set_option maxHeartbeats 11540000
set_option maxRecDepth 11546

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
theorem payment (p : Paired L) (v : Visible L X) (d : Bool) (w : Win n) :
    2*charge d X w≤row d L w := by
  have h := TernMeasure.twice p v w
  rw [gate]
  cases d <;> cases a : oddStars w <;> simp [charge,a] <;> exact h

theorem total (p : Paired L) (v : Visible L X) (d : Bool) (B : List (Win n)) :
    2*cost d X B≤bill d L B := by
  induction B with
  | nil => exact Nat.zero_le _
  | cons w B ih =>
    rw [cons]
    change 2*(charge d X w+cost d X B)≤_
    rw [Nat.mul_add]
    exact Nat.add_le_add (payment p v d w) ih

theorem chargeBound (p : Paired L) (v : Visible L X) (d : Bool) :
    2*wt d X≤(L.map fun g => wt d (sig g)).sum := by
  have u := total p v d (windows n)
  simpa only [bill,IbisCount.actual] using u

end Ternary.TernWire
