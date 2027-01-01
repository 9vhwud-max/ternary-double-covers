import Ternary.HemlockAlignMinmax

/-! Linear labels obtained from actual occurrence indicators. -/
namespace Ternary.HemlockKern
open Cycle Lift
set_option maxHeartbeats 12940000
set_option maxRecDepth 12946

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
def code : List (Box n) → Set n → Prop
  | [], F => F=IbisPrice.nil n
  | b::L, F => ∃ G, code L G ∧ (F=G ∨ F=add (sig b) G)

theorem empty (L : List (Box n)) : code L (IbisPrice.nil n) := by
  induction L with
  | nil => rfl
  | cons b L ih => exact ⟨_,ih,Or.inl rfl⟩

theorem basic (e : b ∈ L) : code L (sig b) := by
  induction L with
  | nil => cases e
  | cons a L ih =>
    rcases List.mem_cons.mp e with t|t
    · subst a
      exact ⟨_,empty L,Or.inr (by funext x; simp [add,IbisPrice.nil])⟩
    exact ⟨_,ih t,Or.inl rfl⟩

theorem entire (L : List (Box n)) : code L (shade L) := by
  induction L with
  | nil => rfl
  | cons b L ih => exact ⟨_,ih,Or.inr (IbisWhole.cons _ _)⟩

end Ternary.HemlockKern
