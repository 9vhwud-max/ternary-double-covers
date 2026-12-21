import Ternary.VaultBase

namespace Ternary.VaultEx
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open scoped Classical
set_option maxHeartbeats 4000000

private def tag (i : Fin 4) : Cut := if h : i.val < 3 then some ⟨i.val,h⟩ else none

set_option maxHeartbeats 16000000 in
theorem light (w : Window 5) : N w ≤ 2 := by
  have f : ∀ a b c d e : Fin 4, N (tag a,tag b,tag c,tag d,tag e,()) ≤ 2 := by
    decide +kernel
  let encode (u : Cut) : Fin 4 := match u with
    | some a => a.castSucc
    | none => 3
  have eq (a) : tag (encode a) = a := by cases a <;> decide +revert +kernel
  have z := f (encode w.1) (encode w.2.1) (encode w.2.2.1) (encode w.2.2.2.1) (encode w.2.2.2.2.1)
  simp only [eq] at z
  exact z

theorem quietSlice {w : Window 6} (h : axis w 0 = none) : count L w ≤ 2 := by
  have e : w = at5 w.2 := Prod.ext h rfl
  rw [e,sync]
  exact light _

end Ternary.VaultEx
