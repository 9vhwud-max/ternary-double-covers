import Ternary.OrchidScreenBalance

/-! Choose one ordinary branch cheaply on the original list. -/
namespace Ternary.OrchidScreen
open Cycle Lift
set_option maxHeartbeats 21760000
set_option maxRecDepth 21766

open Lower Chart
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineRail NerineTwo NerineWide OleariaFace OleariaShare OleariaScope
variable {α : Type} {X Y Z U V W : List α} {x y z : α}
variable {p q s t : α → Bool} {P : List (α → Bool)}
variable {C : List (Col α)} {c A B : Col α} {d k n : Nat}
variable {i j a b e f : Fin 3}
open OrchidSilence
open OrchidUnit
open OrchidWitness
open OrchidTest
open OrchidCost
open OrchidLines
open OrchidMoney
open OrchidMass
theorem choose (h : Thin (c::C) Y) :
    ∃ i : Fin 3, (i=0 ∨ i=1) ∧ Thin C (Y.filter (c i)) ∧
      2*(Y.filter (c i)).length≤Y.length := by
  have w : Links (c::C) [] Y := ⟨by simp,h⟩
  have g := NerineWide.sum w []
  rw [zero,zero,zero] at g
  have v (i : Fin 3) : Thin C (Y.filter (c i)) :=
    fun _ a _ b => h _ (List.mem_cons_of_mem _ a) _ (List.mem_filter.mp b).1
  by_cases a : 2*(Y.filter (c 0)).length≤Y.length
  · exact ⟨0,Or.inl rfl,v _,a⟩
  exact ⟨1,Or.inr rfl,v _,by omega⟩

end Ternary.OrchidScreen
