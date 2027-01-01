import Ternary.HemlockShadowBroken

/-! Testing three distinct nonzero colors. -/
namespace Ternary.HemlockCode
open Cycle Lift
set_option maxHeartbeats 13010000
set_option maxRecDepth 13016

open TraceLine (Pt Even)
open TraceList (Null Free Linear Total reduceAt)
open IbisRegion (Set rank Within points)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisFour (dim Supported)
open IbisPrice (full)
open IbisTilt (Incl cap)
open IbisCases (site scope)
open TwinstarMissing (less off)
open TwinstarCode (deg onSet)
variable {n d i j : Nat} {x y : Pt n} {A B C : List (Pt n)}
variable {U V J : Set n → Prop} {X Y Z W F G : Set n}
open HemlockRate (rate)
open HemlockPoint (Reads)
open HemlockTight (Bound Tight Positive)
open HemlockCross (Good)
open HemlockBounds (Common)
open HemlockRead (dot)
open HemlockPair (silent)
open TracePoint (point)
open IbisBound (sig)
open IbisSlice (add)
open IbisWhole (shade)
open IbisPoint (price)
open IbisSum (keep meets)
open TernShift (Paired)
variable {L M R : List (Box n)} {b g : Box n}
open HemlockKern (code load)
open HemlockScale (Check)
open HemlockForce (Residual)
open TraceLine (set)
variable {t u : Fin n} {a b c : Fin 3}
def oddAt (H : Set n) (x : Pt n) (t : Fin n) :=
  H (set x t 0) ^^ H (set x t 1) ^^ H (set x t 2)

def three (r s v : Fin 3 → Bool) :=
  (r 0 || r 1 || r 2) && (s 0 || s 1 || s 2) && (v 0 || v 1 || v 2)

def red (F G : Set n) := cap F (comp G)

def rainbow (F G : Set n) (x : Pt n) (t : Fin n) :=
  three (fun i => red F G (set x t i)) (fun i => red G F (set x t i))
    (fun i => cap F G (set x t i))

theorem existsOdd (h : ¬Even X) : ∃ x t, oddAt X x t=true := by
  apply Classical.byContradiction
  intro e
  apply h
  intro x t
  change oddAt X x t=false
  cases w : oddAt X x t with
  | false => rfl
  | true => exact False.elim (e ⟨x,t,w⟩)

end Ternary.HemlockCode
