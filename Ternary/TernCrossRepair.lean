import Ternary.TernCrossSmall

/-! Rank bound after allowing errors on an arbitrary region. -/
namespace Ternary.TernCross
open Cycle Lift
set_option maxHeartbeats 11570000
set_option maxRecDepth 11576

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
def Repairs (L : List (Box n)) (Y : Set n) :=
  ∃ X, Visible L X ∧ ∀ x, Y x=false → X x=true

theorem rankCost (h : Double L) (t : Repairs L Y) :
    2*2^n+(pairs L-2)+(2-pairs L)≤L.length+2*rank Y := by
  obtain ⟨X,v,u⟩ := t
  have g : rank (comp X)≤rank Y := by
    apply IbisPrice.mono
    intro x e
    cases z : Y x with
    | true => rfl
    | false => simp [comp,u x z] at e
  have j := uniform h v
  omega

theorem threshold (h : Double L) (t : Repairs L Y)
    (e : 2*rank Y≤2^n+(pairs L-2)+(2-pairs L)) : 2^n≤L.length := by
  have j := rankCost h t
  omega

end Ternary.TernCross
