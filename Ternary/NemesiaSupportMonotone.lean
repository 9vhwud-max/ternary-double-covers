import Ternary.NemesiaTracePositive

/-! Pass admissibility to a shorter list or fewer columns. -/
namespace Ternary.NemesiaSupport
open Cycle Lift
set_option maxHeartbeats 20450000
set_option maxRecDepth 20456

open Lower Chart
variable {α : Type} {k m n d : Nat} {X Y Z : List α}
open NemesiaColumn
variable {Q R : List (Col α)} {q r : Col α} {z : α} {p f g : α → Bool}
variable {P : Nat → Prop}
open NemesiaTrace

theorem restrict_good (h : Proper Q X) (v : Y.Sublist X) (u : R ⊆ Q) :
    Proper R Y := fun z hz q hq => h z (v.subset hz) q (u hq)

theorem tail_good (h : Proper (q::Q) X) (f : α → Bool) :
    Proper Q (X.filter f) :=
  restrict_good h List.filter_sublist (fun _ p => List.mem_cons_of_mem _ p)

end Ternary.NemesiaSupport
