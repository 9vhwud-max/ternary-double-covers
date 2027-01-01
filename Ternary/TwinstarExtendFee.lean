import Ternary.TwinstarExtendPrice

/-! If the tail cannot pay, each bad set needs the leading occurrence. -/
namespace Ternary.TwinstarExtend
open Cycle Lift
set_option maxHeartbeats 12040000
set_option maxRecDepth 12046

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point)
open IbisRegion (Set rank)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisLift (part)
open IbisSettle (Win read)
open IbisWindow (windows)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisTilt (Incl cap)
open IbisPrice (full)
open IbisPoint (price Selection Test)
open TernShift (Dark Paired Visible)
open TernPhase (bit)
variable {n r : Nat} {x : Pt n} {a b c : Fin 3}
variable {X Y Z : Set n} {P Q : Set (n+1)} {g : Box n}
variable {L M R : List (Box n)} {w : Win n}
open TraceList (Null Free Total)
open IbisSum (meets keep)
open IbisCases (Picks)
open IbisCarry (rest send)
open SkylitDark (Demand Safe)
open SkylitBound (Cross)
variable {A B C : List (Pt n)} {U : List (Pt (n+1))}
open IbisCases (site scope)
open IbisRegion (Within points)
variable {W : Set n} {y : Pt n} {d : Nat}
open TwinstarMissing (less off Critical)
open TwinstarRobust (localRank lost)
open TwinstarGraph (Every Rooted)
open TraceList (Linear)
variable {V J : Set n → Prop} {F G : Set n}
open TwinstarCode (deg onSet)
def Fits (V : Set n → Prop) (X : Set n) (L : List (Box n)) :=
  ∀ Y, Incl Y X → deg V Y≤price L Y

def Short (V : Set n → Prop) (X : Set n) (L : List (Box n)) (Y : Set n) :=
  Incl Y X ∧ price L Y<deg V Y

theorem capOne (h : Fits V X (g::L)) (u : Incl Y X) : deg V Y≤price L Y+1 := by
  have r := h Y u
  rw [priceStep] at r
  split at r <;> omega

theorem forced (h : Fits V X (g::L)) (u : Short V X L Y) : meets Y g=true := by
  have r := h Y u.1
  have k := u.2
  rw [priceStep] at r
  cases e : meets Y g with
  | false => rw [e] at r; simp at r; omega
  | true => rfl

end Ternary.TwinstarExtend
