import Ternary.TernPhaseBit

/-! The half lift commutes with reading a window. -/
namespace Ternary.TernPhase
open Cycle Lift
set_option maxHeartbeats 11490000
set_option maxRecDepth 11496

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
def Lifted (k : Nat) (f : Field n) (X : Set n) :=
  ∀ x, f x%(2*k)=k*bit (X x)

theorem integrate {k : Nat} {f : Field n} (h : 0<k) (u : Lifted k f X) (w : Win n) :
    integral f w%(2*k)=k*bit (read X w) := by
  induction n with
  | zero => exact u _
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    have v (a : Fin 3) := ih (X:=IbisLift.part X a) (f:=fun x => f (grow a x))
      (fun x => u (grow a x)) w
    cases a with
    | some a => exact v a
    | none => exact three _ _ _ _ _ _ _ (v 0) (v 1) (v 2) h

def half (f : Field n) : Set n := fun x => decide (f x%4=2)

theorem halfLift {f : Field n} (h : ∀ x, f x%2=0) : Lifted 2 f (half f) := by
  intro x
  have a := h x
  change f x%4=2*bit (half f x)
  simp [bit,half]
  split <;> omega

end Ternary.TernPhase
