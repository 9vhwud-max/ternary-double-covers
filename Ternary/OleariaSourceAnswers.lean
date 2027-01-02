import Ternary.OleariaScopeTail

/-! The ordinary first-class answer is opposite to the special answer. -/
namespace Ternary.OleariaSource
open Cycle Lift
set_option maxHeartbeats 21580000
set_option maxRecDepth 21586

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
theorem answers (h : Block k (c::C) X Y) (a : x∈X) : c 2 x=(!c 0 x) := by
  have t := h.2 _ a c List.mem_cons_self
  have z := h.1.1.1 c List.mem_cons_self _ a
  unfold arity at t
  rw [←z] at t
  cases p : c 0 x <;> cases q : c 2 x <;> simp_all

end Ternary.OleariaSource
