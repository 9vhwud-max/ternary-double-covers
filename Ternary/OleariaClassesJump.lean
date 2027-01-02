import Ternary.OleariaClassesLayer

/-! The full third-letter list satisfies the gap hypothesis. -/
namespace Ternary.OleariaClasses
open Cycle Lift
set_option maxHeartbeats 21590000
set_option maxRecDepth 21596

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
theorem jump (h : Rail 2 C X Y) :
    Jump (2^C.length) 1 Y (special C) := by
  intro P s
  rw [Nat.one_mul]
  have z := classes h s
  omega

end Ternary.OleariaClasses
