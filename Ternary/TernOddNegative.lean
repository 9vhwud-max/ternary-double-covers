import Ternary.TernTracePhysical

/-! A negative local sign is always an actual incidence. -/
namespace Ternary.TernOdd
open Cycle Lift
set_option maxHeartbeats 11600000
set_option maxRecDepth 11606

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
theorem clean (b : Box n) (x : Pt n) : TernFlux.Clean (wave b x) := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    rw [wave]
    apply TernFlux.product _ (ih b.2 _)
    cases b.1 <;> simp only [coeff,TernFlux.Clean] <;> split <;> try decide
    split <;> decide

def neg (b : Box n) (x : Pt n) := if wave b x%4=3 then 1 else 0

theorem signed (b : Box n) (x : Pt n) :
    wave b x%4=hit b (point x)+2*neg b x := by
  have p := TernWave.modTwo b x
  have h := clean b x
  unfold TernFlux.Clean at h
  unfold neg
  split <;> omega

theorem present (p : neg g x=1) : hit g (point x)=1 := by
  have a := signed g x
  have b := TernWave.modTwo g x
  have c := clean g x
  unfold TernFlux.Clean at c
  omega

end Ternary.TernOdd
