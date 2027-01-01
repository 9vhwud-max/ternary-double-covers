import Ternary.FreesiaCountSum

/-! A recurrence on the number of rows with varying palettes. -/
namespace Ternary.FreesiaRank
open Cycle Lift
set_option maxHeartbeats 17270000
set_option maxRecDepth 17276

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaScale FreesiaDraw FreesiaPaint FreesiaTable FreesiaVector FreesiaMatched FreesiaCount
def width (k c : Nat) := c^(2*k)+1

def rank : Nat → Nat → Nat
  | 0,_ => 1
  | k+1,c => width k c * rank k (c^(width k c))

def tax (k c q : Nat) := if k=0 then 1 else c^(q*q)

def factor : Nat → Nat → Nat
  | 0,_ => 1
  | k+1,c =>
    let q := width k c
    FreesiaScale.cost q * ((tax k c q)^(rank k (c^q)) * factor k (c^q))

theorem rank_pos (k c : Nat) : 0<rank k c := by
  induction k generalizing c with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [rank]
    exact Nat.mul_pos (Nat.succ_pos _) (ih _)

end Ternary.FreesiaRank
