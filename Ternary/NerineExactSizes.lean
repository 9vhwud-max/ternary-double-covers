import Ternary.NerineExactActual

/-! The class distinguishing the two ordinary letters has just three size options. -/
namespace Ternary.NerineExact
open Cycle Lift
set_option maxHeartbeats 21220000
set_option maxRecDepth 21226

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineSift NerineCouple NerineStable NerineCells NerineCommon
variable {C D : List (Col α)} {c : Col α} {d : Nat}
open NerineRail
open NerineTwo
open NerineWide
open NerineJoin
open NerinePrice
open NerineTrace
open NerineExtent
open NerineConsequence NemesiaLabel
open NerineTransfer
open NerineEscort
theorem sizes {U V : List (Box d)} (h : Double (U++V)) (v : Synced U V) :
    V.length=0 ∨ V.length=2^d ∨ V.length=2*2^d := by
  obtain ⟨b,e,a⟩ := counts (rail h v)
  rw [columns,table_size] at a
  have r : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases r with rfl | rfl | rfl <;> simp [a,Nat.mul_comm]

end Ternary.NerineExact
