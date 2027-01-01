import Ternary.IbisTiltSubmodular

/-! Count occurrences not contained in the current observation region. -/
namespace Ternary.IbisMasks
open Cycle Lift
set_option maxHeartbeats 11080000
set_option maxRecDepth 11086

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
open IbisSlice (comp)
open IbisPrice (full)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisWhole (shade)
variable {n d : Nat} {x y : Pt n} {A B : List (Pt n)}
variable {X Y Z W U : Set n} {g : Box n} {L M : List (Box n)}
open IbisTilt (Incl cap)
open Classical in
noncomputable def mask (g : Box n) (X : Set n) :=
  if Incl (sig g) X then 0 else 1

noncomputable def fee (L : List (Box n)) (X : Set n) := (L.map fun g => mask g X).sum

theorem waived (h : Incl (sig g) X) : mask g X=0 := by
  simp [mask,h]

theorem paid (h : ¬Incl (sig g) X) : mask g X=1 := by
  simp [mask,h]

theorem small (g : Box n) (X : Set n) : mask g X≤1 := by
  unfold mask; split <;> decide

theorem cons (g : Box n) (L : List (Box n)) (X : Set n) :
    fee (g::L) X=mask g X+fee L X := rfl

theorem limited (L : List (Box n)) (X : Set n) : fee L X≤L.length := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons g L ih =>
    rw [cons,List.length_cons]
    have a := small g X
    omega

end Ternary.IbisMasks
