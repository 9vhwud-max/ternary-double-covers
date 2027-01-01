import Ternary.TernUnionAllowance

/-! Combining low-rank exceptions with arbitrary overlapping repair boxes. -/
namespace Ternary.TernUnion
open Cycle Lift
set_option maxHeartbeats 11640000
set_option maxRecDepth 11646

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
open TernEven (defect)
variable {F : Set n} {s : Bool} {Q : List (Box n)}
theorem repair (h : Double L) (u : Visible L (comp X)) (Q : List (Box n)) :
    2*2^n+correction L Q≤L.length+2*Q.length+2*rank (add X (shade Q)) := by
  have a := TernEdge.price L Q
  have b := TernCross.atLeast h
  have v := allowed (TernEdge.parity (TernShift.even h) Q)
    (show 2≤(TernEdge.pad L Q).length by omega) (TernEdge.permit u Q)
  rw [a.1,a.2] at v
  unfold correction
  omega

theorem exception (h : Double L) (u : Visible L (comp X))
    (v : ∀ x, Y x=false → X x=shade Q x) :
    2*2^n+correction L Q≤L.length+2*Q.length+2*rank Y := by
  have t : rank (add X (shade Q))≤rank Y := by
    apply IbisPrice.mono
    intro x e
    cases a : Y x with
    | true => rfl
    | false => simp [add,v x a] at e
  have r := repair h u Q
  omega

end Ternary.TernUnion
