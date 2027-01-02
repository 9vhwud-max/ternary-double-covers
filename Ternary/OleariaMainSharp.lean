import Ternary.OleariaMainSize

/-! A triangle of pairs attains the new constant. -/
namespace Ternary.OleariaMain
open Cycle Lift
set_option maxHeartbeats 21660000
set_option maxRecDepth 21666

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
open OleariaFloor
def left : List (Box 1) := [(.omitOne 2,())]
def right : List (Box 1) := [(.omitOne 0,()),(.omitOne 1,())]

theorem sharp : Double (left++right) ∧ Synced left right ∧
    3*2^1=2*(left++right).length := by
  refine ⟨?_,?_,rfl⟩
  · rintro ⟨t,u⟩
    cases u
    exact (show ∀ t : Fin 3, tally (left++right) (t,())=2 from by decide) t
  · constructor
    · intro c hc x hx
      simp [columns,NerineTransfer.table] at hc
      have w : x=(Side.omitOne 2,()) := List.mem_singleton.mp hx
      subst c x
      rfl
    · intro c hc x hx
      simp [columns,NerineTransfer.table] at hc
      have w : x=(Side.omitOne 0,()) ∨ x=(Side.omitOne 1,()) := by
        rcases List.mem_cons.mp hx with u | u
        · exact Or.inl u
        exact Or.inr (List.mem_singleton.mp u)
      subst c
      rcases w with rfl | rfl <;> decide

end Ternary.OleariaMain
