import Ternary.OleariaSourceDivide

/-! Every selected bill in a double cover is zero, one or two units. -/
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
theorem classes (h : Rail 2 C X Y) (s : P.Sublist (special C)) :
    bill Y P=0 ∨ bill Y P=2^C.length ∨ bill Y P=2*2^C.length := by
  obtain ⟨a,b,v,z,_⟩ := NerinePrice.value h s
  have t : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases t with rfl | rfl | rfl <;> simp [v,Nat.mul_comm]

end Ternary.OleariaClasses
