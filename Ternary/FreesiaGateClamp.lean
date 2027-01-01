import Ternary.FreesiaSpreadDistance

/-! Charge the whole degree of a high window exactly once. -/
namespace Ternary.FreesiaGate
open Cycle Lift
set_option maxHeartbeats 17430000
set_option maxRecDepth 17436

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
open FreesiaCut
open FreesiaJoint
open FreesiaSpread
theorem clamp (h : Double L) (hr : 0<r) (c : Window d) :
    2*degree L c ≤ (2^r-2)*spreadAt L c + 2*d*high L r c := by
  by_cases e : 2^r≤countAt L c
  · rw [high,yes e,Nat.mul_one]
    have := degree_cap L c
    omega
  have a : countAt L c≤2^r-2 :=
    even_gate hr _ (even_units h c) (Nat.lt_of_not_ge e)
  exact Nat.le_trans (diameter h c)
    (Nat.le_trans (Nat.mul_le_mul_right _ a) (Nat.le_add_right _ _))

end Ternary.FreesiaGate
