import Ternary.HemlockCodeDetect

/-! Three selected color counts in one occurrence. -/
namespace Ternary.HemlockPayment
open Cycle Lift
set_option maxHeartbeats 13020000
set_option maxRecDepth 13026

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
open HemlockCode (red rainbow oddAt)
def Balanced (L : List (Box n)) (A : List (Pt n)) (F G : Set n) :=
  ∀ b ∈ L, dot A (red F G) (sig b)=dot A (cap F G) (sig b) ∧
    dot A (red G F) (sig b)=dot A (cap F G) (sig b)

theorem difference (F G : Set n) : red F G = add F (cap F G) := by
  funext x
  simp only [red,cap,comp,add]
  cases F x <;> cases G x <;> rfl

theorem other (F G : Set n) : red G F = add G (cap F G) := by
  rw [difference]
  have t : cap G F=cap F G := by funext x; exact Bool.and_comm _ _
  rw [t]

end Ternary.HemlockPayment
