import Ternary.TernShiftSum

/-! The entire signed agreement pattern is invisible on dark windows. -/
namespace Ternary.TernShift
open Cycle Lift
set_option maxHeartbeats 11520000
set_option maxRecDepth 11526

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
def Dark (L : List (Box n)) (w : Win n) :=
  ∀ b ∈ L, read (sig b) w=false

def Visible (L : List (Box n)) (X : Set n) :=
  ∀ w, Dark L w → read X w=false

theorem off (d : Dark L w) : integral (height L) w%4=0 := by
  induction L with
  | nil => rw [height,TernVolt.zero]
  | cons b L ih =>
    rw [height,TernVolt.sum,Nat.add_mod,TernFlux.unmarked (d _ (by simp)),
      ih (fun g p => d g (by simp [p]))]

theorem visible (h : Paired L) : Visible L (level L) := by
  intro w d
  have u := readLift h w
  rw [off d] at u
  cases a : read (level L) w
  · rfl
  · rw [a] at u; contradiction

end Ternary.TernShift
