import Ternary.TernFluxSilence

/-! Half the signed amplitude of an arbitrary even family. -/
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
def height : List (Box n) → Field n
  | [] => fun _ => 0
  | b::L => fun x => wave b x+height L x

def level (L : List (Box n)) := TernPhase.half (height L)

def Paired (L : List (Box n)) := ∀ x : Pt n, tally L (point x)%2=0

theorem even (h : Double L) : Paired L := by
  intro x
  rw [h]

theorem parity (L : List (Box n)) (x : Pt n) :
    height L x%2=tally L (point x)%2 := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    change (wave b x+height L x)%2=(hit b (point x)+tally L (point x))%2
    rw [Nat.add_mod,TernWave.modTwo,ih]
    have u := TernWave.modTwo b x
    conv => rhs; rw [Nat.add_mod,←u,Nat.mod_mod]
    rw [u]

theorem readLift (h : Paired L) (w : Win n) :
    integral (height L) w%4=2*TernPhase.bit (read (level L) w) :=
  TernPhase.integrate (by decide) (TernPhase.halfLift fun x =>
    (parity L x).trans (h x)) w

end Ternary.TernShift
