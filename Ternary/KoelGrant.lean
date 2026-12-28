import Ternary.KoelTest

/-! Transfer plane prices from the compressed rows to all ticket counts. -/
namespace Ternary.Koel
open Lower Chart
set_option maxHeartbeats 2930000
set_option maxRecDepth 4096

open Poliolimnas Greylag
open Bluebill
structure Grant (x y : Note) (k r : Nat) : Prop where
  bounded : k≤9
  lines : forced x.a y.b + addOn x y ≤ 2*r
  across : k + addOn x y ≤ 2*r

def fee (k r : Nat) : Nat → Nat := fun o => ticket o k r

structure Receipt (c : Nat) (x y z : Note) (A B C : Nat → Nat) : Prop where
  plain : 14001+300*(c%2)+tax 2 x.n+tax 2 y.n+tax 2 z.n ≤
    baseFees c x y z+A 3+B 3+C 3
  regular : 14401+tax 0 x.n+tax 0 y.n+tax 1 z.n ≤
    baseFees c x y z+A 0+B 0+C 1
  special : 2≤c → 14401+tax 1 x.n+tax 1 y.n+tax 1 z.n ≤
    baseFees c x y z+A 2+B 2+C 2

theorem forced_le (a b : Nat) (x : a≤3) (y : b≤3) : forced a b≤9 := by
  have t : ∀ a b : Fin 4, forced a.val b.val≤9 := by decide
  exact t ⟨a,Nat.lt_succ_of_le x⟩ ⟨b,Nat.lt_succ_of_le y⟩

theorem meet_price {x y u v : Note} {c k r o : Nat}
    (h : Grant x y k r) (a : ValidNote c x) (b : ValidNote c y)
    (f : Under u x) (g : Under v y) (m : o≤3) : floorFee o u v≤fee k r o := by
  have p := a.1;have q := b.1
  have t : addOn u v≤addOn x y := by unfold Under addOn at *;omega
  have l := h.lines;have j := h.across
  have e : forced u.a v.b=forced x.a y.b := by rw [f.1,g.2.1]
  apply lower_price m _ _ h.bounded
  · omega
  · omega
  · unfold Under addOn at *;omega
  exact forced_le _ _ (by rw [f.1];omega) (by rw [g.2.1];omega)

end Ternary.Koel
