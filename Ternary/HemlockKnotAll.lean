import Ternary.HemlockTrialAllowance

/-! Independent coordinates in the unrestricted ambient space. -/
namespace Ternary.HemlockKnot
open Cycle Lift
set_option maxHeartbeats 12980000
set_option maxRecDepth 12986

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
def anyWord (_F : Set n) := True

theorem linear (n : Nat) : Linear (anyWord (n:=n)) :=
  fun {_ _} _ _ => True.intro

theorem independent (p : A.Nodup) (t : Within X A) : Free (onSet anyWord X) A := by
  induction A with
  | nil => exact True.intro
  | cons x A ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp p
    refine ⟨⟨site x,⟨True.intro,?_⟩,IbisCases.atSite.mpr rfl,?_⟩,
      ih b (fun y h => t y (List.mem_cons_of_mem _ h))⟩
    · intro y s
      rw [IbisCases.atSite.mp s]
      exact t _ (by simp)
    intro y e
    cases f : site x y with
    | false => rfl
    | true =>
      rw [IbisCases.atSite.mp f] at e
      exact False.elim (a e)

end Ternary.HemlockKnot
