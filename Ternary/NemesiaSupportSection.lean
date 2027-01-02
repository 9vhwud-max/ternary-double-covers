import Ternary.NemesiaSupportMonotone

/-! Restrict to any prescribed trit and drop the first column. -/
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

theorem tail_alive (h : Alive (q::Q) X) (f : α → Bool) :
    Alive Q (X.filter f) :=
  fun z hz r hr => h z (List.mem_filter.mp hz).1 r (List.mem_cons_of_mem _ hr)

theorem perm_good (h : Proper Q X) (e : Q.Perm R) : Proper R X :=
  fun z hz r hr => h z hz r (e.mem_iff.mpr hr)

end Ternary.NemesiaSupport
