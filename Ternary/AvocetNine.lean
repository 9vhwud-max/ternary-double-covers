import Ternary.AvocetInteger

/-! Nine-dimensional lower bound from two transverse low-rank prices and the volume mod 32. -/
namespace Ternary.Avocet
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Larch
set_option maxHeartbeats 24000000

variable {L : List (Box 9)}

theorem lower9 (h : Double L) : 504 ≤ L.length := by
  apply Nat.le_of_not_gt; intro hm
  have h5 : C L 0 = 0 → C L 1 = 5 → 14 ≤ C L 2 := by
    intro a b
    have r := Myrtle.blank_half h a
    have := Myrtle.partition L
    have := Hazel.sparse (m:=2) h (by decide) (by omega)
    omega
  exact contradiction9 (Hazel.base_price h) h5 (seven (by decide) h)
    (Hazel.mod32 h) (sixth h) (seventh h) (eighth h) (lifted h) (upper h (by omega))

theorem gap (h : Double L) (p : L.length < 2^9) :
    ∃ u, 1 ≤ u ∧ u ≤ 8 ∧ L.length + u = 512 :=
  ⟨512-L.length,by omega,by have := lower9 h; omega,by omega⟩

end Ternary.Avocet
