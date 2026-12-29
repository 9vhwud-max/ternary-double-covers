import Ternary.FantailshrikeRows

/-! Exchange input and output sums in the signed energy inequality. -/
namespace Ternary.Fantailshrike
open Lower Chart
set_option maxHeartbeats 3980000
set_option maxRecDepth 4096

open scoped Classical
open Longbill Crowtit Hawkowl Torrentduck Shortwing Coalcrest
variable {d : Nat} {x y z : Window d} {s : Cut} {q : Window d}
variable {α : Type} {t : Window d → α} {a b : α} {P : List α}
variable {f : Window d → Int} {G E B : Window d → Prop}
theorem transfer (h : Sparse f G) (r : ∀ y, G y → t y∈P) (p : P.Nodup)
    (n : ∀ z, B z → Two G q z)
    (z0 : ∀ z, E z → run q f z=0)
    (w : ∀ z, ¬E z → ¬B z → Clear G q t z) :
    value (grid d) (fun y => value (grid d) (gain q G E t f y)) ≤
      value (grid d) (fun y => value (grid d) (debt q G B f y)) := by
  have v := Crowtit.mono (grid d) (fun z _ => row h r p n z0 w z)
  rw [plus,no_bill,Int.zero_add] at v
  rw [exchange,exchange (grid d) (grid d) (debt q G B f)]
  exact v

end Ternary.Fantailshrike
