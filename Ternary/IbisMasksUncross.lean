import Ternary.IbisMasksPrice

/-! The fee and the combined observation score are submodular. -/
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
theorem cut (g : Box n) (X Y : Set n) :
    mask g (cap X Y)+mask g (cup X Y)≤mask g X+mask g Y := by
  have h := small g (cap X Y)
  have t := small g (cup X Y)
  by_cases a : Incl (sig g) X
  · rw [waived (IbisTilt.trans a (IbisTilt.left _ Y)),waived a]
    by_cases b : Incl (sig g) Y
    · rw [waived (IbisTilt.both a b)]; omega
    rw [paid b]; omega
  rw [paid a]
  by_cases b : Incl (sig g) Y
  · rw [waived (IbisTilt.trans b (IbisTilt.right X _))]; omega
  rw [paid b]; omega

theorem sub (L : List (Box n)) (X Y : Set n) :
    fee L (cap X Y)+fee L (cup X Y)≤fee L X+fee L Y := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons g L ih =>
    simp only [cons]
    have a := cut g X Y
    omega

noncomputable def score (L : List (Box n)) (X : Set n) := rank X+fee L X

theorem uncross (L : List (Box n)) (X Y : Set n) :
    score L (cap X Y)+score L (cup X Y)≤score L X+score L Y := by
  have p := sub L X Y
  have q := IbisTilt.rankSub X Y
  unfold score
  omega

end Ternary.IbisMasks
