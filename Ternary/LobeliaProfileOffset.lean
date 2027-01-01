import Ternary.PapyrusBound

/-! Parity of the other line on a transverse page. -/
namespace Ternary.LobeliaProfile
open Cycle Lift
set_option maxHeartbeats 16870000
set_option maxRecDepth 16876

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
/-- The third argument is the transverse line sum at the *same* cell.
    Values are encoded after adding 56. Values on impossible profiles
    may be chosen freely, but must be used consistently in every sum. -/
def tagLine (r m s : Nat) : Nat :=
  if r=0 then
    if m=2 then 29 else if m=3 then 116 else if m=4 then 102 else
    if m=5 then 115 else if m=6 then 53 else 56
  else if r=2 then
    if m=2 then 52 else
    if m=3 then (if s%2=0 then 47 else 80) else
    if m=4 then (if s%2=0 then 72 else 31) else
    if m=5 then (if s%2=0 then 39 else 36) else
    if m=6 then (if s%2=0 then 67 else 46) else 56
  else if r=3 then
    if m=3 then 0 else
    if m=4 then (if s%2=0 then 128 else 51) else
    if m=5 then (if s%2=0 then 21 else 94) else
    if m=6 then (if s%2=0 then 63 else 42) else 56
  else 56

theorem tag_cap (r m s : Nat) : tagLine r m s ≤ 128 := by
  unfold tagLine
  repeat' first | split | decide

theorem outside (r m s : Nat) (h : m=0 ∨ 6<m) : tagLine r m s=56 := by
  simp [tagLine,show m≠2 by omega,show m≠3 by omega,
    show m≠4 by omega,show m≠5 by omega,show m≠6 by omega]

end Ternary.LobeliaProfile
