import Ternary.SorrelTwinBlockZero

/-! Equal profiles have no directed escape. -/
namespace Ternary.SorrelTwinBlock
open Cycle Lift
set_option maxHeartbeats 15260000
set_option maxRecDepth 15266

variable {α ι : Type} {n m j k r : Nat} {a b : Rat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter)
open SorrelRestrict (third thirds)
open SorrelStep (leak)
open SorrelError (Face count)
open SorrelUnion (singletons vol span)
open SorrelVolume (tail low)
open SorrelOpener (stages band)
variable {A : List (Box n)}
open SorrelProfile (avg)
open SorrelVisual (patch)
open SorrelExtreme (bad charge)
open SorrelCore (Safe)
open SorrelSparse (toll Preserves)

open SorrelRank (loose singles relabel covers)
variable {x : Face n} {u v : Box n}
open SorrelCounted (poor checkBox)
open SorrelPanel (half halves)
open SorrelUnion (thin)
open SorrelMany (energy priceTag)
open SorrelRare (LowCost)
open SorrelBroad (heavy)
open SorrelDemandSet (fresh joint)
open SorrelShiftLoss (pairs)
open SorrelAllFace (Escape)
open SorrelSmallBody (own)
variable {P : List (Point n)} {y : Point n}
open SorrelPatchWord (past)
open SorrelTotals (Trail)
open SorrelBridgeSet (limit)
open HemlockWidth (profile)
open HemlockTeller (census occurs)
open HemlockMaps (patterns)
theorem equal (p : profile u=profile v) : fresh u u v=0 := by
  unfold fresh
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [profile,profile] at p
    have b := bit u.1
    have c := bit v.1
    have t := ih (u:=u.2) (v:=v.2) (by omega)
    rw [singletons,joint]
    by_cases w : thin u.1+thin u.1=0
    · rw [ite_eq_left w,t,Nat.add_zero]
      change thin v.1=0
      omega
    rw [ite_eq_right w,t]
    rfl

theorem full (u : Box n) : count (joint u u)+singles u=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,joint,singles]
    have a := ih u.2
    have q := bit u.1
    by_cases w : thin u.1+thin u.1=0
    · rw [ite_eq_left w]
      simp only [Option.isNone,ite_true]
      omega
    rw [ite_eq_right w]
    simp only [Option.isNone,Bool.false_eq_true,ite_false]
    omega

end Ternary.SorrelTwinBlock
