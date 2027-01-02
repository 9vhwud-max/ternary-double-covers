import Ternary.NemesiaTraceLevel

/-! A strictly positive count at every word needs a nonempty list. -/
namespace Ternary.NemesiaTrace
open Cycle Lift
set_option maxHeartbeats 20440000
set_option maxRecDepth 20446

open Lower Chart
variable {α : Type} {k m n d : Nat} {X Y Z : List α}
open NemesiaColumn
variable {Q R : List (Col α)} {q r : Col α} {z : α} {p f g : α → Bool}
variable {P : Nat → Prop}

theorem positive (hk : 0<k) (h : Grid k Q X) : 0<X.length := by
  induction Q generalizing X with
  | nil => change X.length=k at h; omega
  | cons q Q ih =>
    exact Nat.lt_of_lt_of_le (ih (section_at h 0)) List.filter_sublist.length_le

end Ternary.NemesiaTrace
