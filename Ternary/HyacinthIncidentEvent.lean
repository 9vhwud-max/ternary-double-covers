import Ternary.HyacinthVertexLinear

/-! Price one event using all marked occurrences at its own window. -/
namespace Ternary.HyacinthIncident
open Cycle Lift
set_option maxHeartbeats 18400000
set_option maxRecDepth 18406

open Lower Chart FuchsiaRule
open HyacinthScale HyacinthAtom HyacinthProfile HyacinthIntegral
open HyacinthRow HyacinthPopulation
open FuchsiaTransfer (CoMarks)
open FuchsiaSelect (flag)
open GentianVolume (volume)
variable {n q m Y Z H R t a l : Nat} {v : Bool} {α : Type}
variable {g : Box n → Box n → Bool} {B C : Box n} {A : List (Box n)} {x : Window n}
open HyacinthVertex
def Event (g : Box n → Box n → Bool) (A : List (Box n)) :=
  CoMarks A (fun B C => g B C=true)

theorem price (s : Simple g) (z : Scale q A.length) (x : Window n) :
    q*flag (Event g A x) ≤ site g A x (credit q A.length) := by
  unfold flag
  split
  next h =>
    obtain ⟨B,u,C,w,b,c,e⟩ := h
    rw [Nat.mul_one]
    exact full s z (List.length_filter_le _ _)
      (List.mem_filter.mpr ⟨u,decide_eq_true b⟩)
      (List.mem_filter.mpr ⟨w,decide_eq_true c⟩) e
  next => simp

end Ternary.HyacinthIncident
