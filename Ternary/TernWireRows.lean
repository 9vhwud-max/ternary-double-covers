import Ternary.TernMeasurePay

/-! Total mark cost by star parity, retaining occurrences. -/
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
def bill (d : Bool) (L : List (Box n)) (B : List (Win n)) :=
  (L.map fun g => cost d (sig g) B).sum

def row (d : Bool) (L : List (Box n)) (w : Win n) :=
  (L.map fun g => charge d (sig g) w).sum

theorem gate (d : Bool) (L : List (Box n)) (w : Win n) :
    row d L w=if oddStars w=d then TernMeasure.count L w else 0 := by
  induction L with
  | nil => simp [row,TernMeasure.count]
  | cons b L ih =>
    change charge d (sig b) w + row d L w=_
    rw [ih,TernMeasure.count]
    cases d <;> cases a : oddStars w <;> simp [charge,a,TernPhase.bit]

theorem cons (d : Bool) (L : List (Box n)) (w : Win n) (B : List (Win n)) :
    bill d L (w::B)=row d L w+bill d L B := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    change charge d (sig b) w+cost d (sig b) B + bill d L (w::B)=
      charge d (sig b) w + row d L w + (cost d (sig b) B+bill d L B)
    rw [ih]
    omega

end Ternary.TernWire
