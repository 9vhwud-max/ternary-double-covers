import Ternary.IbisParityOdd

/-! Subadditivity of the two parities separately under symmetric difference. -/
namespace Ternary.IbisParity
open Cycle Lift
set_option maxHeartbeats 10900000
set_option maxRecDepth 10906

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
variable {P : Set (n+1)}
open IbisLift (part)
open IbisPrice (full)
open IbisThree (trace spread)
open IbisSlice (comp)
open IbisWide (E O wt)
open IbisSettle (Win read oddStars)
open IbisWindow (windows)
theorem onList (d : Bool) (X Y : Set n) (W : List (Win n)) :
    IbisWindow.cost d (IbisSlice.add X Y) W≤IbisWindow.cost d X W+IbisWindow.cost d Y W := by
  induction W with
  | nil => exact Nat.le_refl _
  | cons w W ih =>
    have p := hitBound d X Y w
    change IbisWindow.charge d (IbisSlice.add X Y) w + IbisWindow.cost d (IbisSlice.add X Y) W ≤
      IbisWindow.charge d X w + IbisWindow.cost d X W +
      (IbisWindow.charge d Y w + IbisWindow.cost d Y W)
    omega

theorem sub (d : Bool) (X Y : Set n) :
    wt d (IbisSlice.add X Y)≤wt d X+wt d Y := by
  simpa only [IbisCount.actual] using onList d X Y (windows n)

end Ternary.IbisParity
