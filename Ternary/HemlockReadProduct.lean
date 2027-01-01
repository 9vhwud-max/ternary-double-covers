import Ternary.HemlockBoundsOptimum

/-! The masked binary pairing. -/
namespace Ternary.HemlockRead
open Cycle Lift
set_option maxHeartbeats 12890000
set_option maxRecDepth 12896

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
def dot : List (Pt n) → Set n → Set n → Bool
  | [], _, _ => false
  | x::A, F, G => (F x && G x) ^^ dot A F G

theorem swap (A : List (Pt n)) (F G : Set n) : dot A F G = dot A G F := by
  induction A with
  | nil => rfl
  | cons x A ih => simp only [dot,Bool.and_comm (F x),ih]

theorem add (A : List (Pt n)) (F G H : Set n) :
    dot A (fun x => F x ^^ G x) H = (dot A F H ^^ dot A G H) := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    rw [dot,ih,dot,dot]
    cases F x <;> cases G x <;> cases H x <;>
      cases dot A F H <;> cases dot A G H <;> rfl

theorem right (A : List (Pt n)) (F G H : Set n) :
    dot A H (fun x => F x ^^ G x) = (dot A H F ^^ dot A H G) := by
  rw [swap,add,swap A F H,swap A G H]

end Ternary.HemlockRead
