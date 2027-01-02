import Ternary.OleariaFloorMiddle

/-! A synchronized double cover has at least three halves of binary size. -/
namespace Ternary.OleariaFloor
open Cycle Lift
set_option maxHeartbeats 21650000
set_option maxRecDepth 21656

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineSift NerineCouple NerineStable NerineCells NerineCommon
variable {C D : List (Col α)} {c : Col α} {d : Nat}
open NerineRail NerineTwo NerineWide NerineExact NerineSignal
open OleariaShare OleariaLocal OleariaFace OleariaTrigger
variable {U V : List (Box d)}
open OleariaScope
open OleariaSource
open OleariaClasses
open OleariaTrace
open OleariaCut
open OleariaSum
open OleariaVolume
open OleariaCover
theorem floor (h : Block 2 C X Y) :
    3*2^C.length≤2*(X.length+Y.length) := by
  obtain ⟨b,v,t⟩ := NerineTrace.counts h.1
  have a : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases a with rfl | rfl | rfl
  · rw [Nat.mul_zero] at t
    rw [twice h t]
    omega
  · rw [Nat.mul_one] at t
    have s := middle h (Nat.le_of_eq t)
    omega
  rw [Nat.mul_two] at t
  omega

end Ternary.OleariaFloor
