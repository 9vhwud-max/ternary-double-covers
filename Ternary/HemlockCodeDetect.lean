import Ternary.HemlockCodeColors

/-! A rainbow line is an odd line of the intersection. -/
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
theorem table : ∀ a b c d e f : Bool,
    (a ^^ b ^^ c)=false → (d ^^ e ^^ f)=false →
    ((a && d) ^^ (b && e) ^^ (c && f)) =
      (((a && !d) || (b && !e) || (c && !f)) &&
       ((d && !a) || (e && !b) || (f && !c)) &&
       ((a && d) || (b && e) || (c && f))) := by decide

theorem detect (p : Even F) (q : Even G) (x : Pt n) (t : Fin n) :
    oddAt (cap F G) x t = rainbow F G x t :=
  table _ _ _ _ _ _ (p x t) (q x t)

theorem existsLine (p : Even F) (q : Even G) (e : ¬ Even (cap F G)) :
    ∃ x t, rainbow F G x t=true := by
  obtain ⟨x,t,h⟩ := existsOdd e
  exact ⟨x,t,(detect p q x t).symm.trans h⟩

end Ternary.HemlockCode
