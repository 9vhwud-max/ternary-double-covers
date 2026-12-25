import Ternary.DrakeShort
import Ternary.PineBound

/-! Reverse charges on wide lines, using also edges missing the second pair. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)}
/-- A reverse charge on the four-mark vertices. A line of degree
two pays eight units, a degree-four vertex pays four. -/
def factor (n : Nat) := if n=2 then 4 else if n=4 then 1 else 0
def debt (n : Nat) := factor n * n

theorem debt_le (n : Nat) : debt n≤4*n := by
  unfold debt factor; split <;> (try split) <;> omega

theorem debt_two {n m r l : Nat} (hl : l%2=1) (hw : l≠3)
    (hn : 2≤n ∧ n<l) (hm : 2≤m ∧ m<l) (hr : 2≤r ∧ r<l)
    (hs : n+m+r=2*l) : debt n + debt m ≤ 4*r := by
  unfold debt factor
  split <;> split <;> (try split) <;> (try split) <;> omega

def unpaid (n a : Nat) := debt n * a
def refund (a p : Nat) := if a=1 then 0 else 4*p

/-- Besides the usual triangle inequalities use them also on edges
that do *not* have a pair on the transverse coordinate. -/
theorem balance (l n m r a b c p q s t : Nat)
    (hl : l%2=1) (hw : l≠3)
    (hx : 2≤n ∧ n<l) (hy : 2≤m ∧ m<l) (hz : 2≤r ∧ r<l)
    (he : n+m+r=2*l)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (fa : a=1 → p=n) (fb : b=1 → q=m) (fc : c=1 → s=r)
    (ht : p+q+s=2*t) (hp : p≤t) (hq : q≤t) (hs : s≤t)
    (hp' : n+t≤l+p) (hq' : m+t≤l+q) (hs' : r+t≤l+s)
    (h : ¬ (a=1 ∧ b=1 ∧ c=1)) :
    unpaid n a + unpaid m b + unpaid r c ≤ refund a p + refund b q + refund c s := by
  have := debt_le n; have := debt_le m; have := debt_le r
  have := debt_two hl hw hx hy hz he
  have := debt_two hl hw hx hz hy (by omega)
  have := debt_two hl hw hy hz hx (by omega)
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;>
    rcases (show c=0 ∨ c=1 by omega) with rfl|rfl <;>
    simp [unpaid,refund] at * <;> omega

end Ternary.Drake
