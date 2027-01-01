import Ternary.LobeliaRatesLight

/-! A second vacancy filter at four marks. -/
namespace Ternary.LobeliaRates
open Cycle Lift
set_option maxHeartbeats 16880000
set_option maxRecDepth 16886

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile
def dark (m x y e : Nat) : Nat :=
  if m=4 then (if x=4 then (if y=4 then (if e=2 then 314044 else if e=3 then 152632 else if e=5 then 80708 else 0) else 0) else 0) else
  if m=5 then (if x=4 then (if y=4 then (if e=0 then 51600 else 0) else if y=5 then (if e=1 then 84934 else 0) else 0) else 0) else
  if m=6 then (if x=4 then (if y=5 then (if e=0 then 114656 else 0) else if y=6 then (if e=0 then 124510 else if e=1 then 10390 else 0) else 0) else if x=5 then (if y=5 then (if e=0 then 18404 else 0) else 0) else 0) else 0

theorem dark_cap (m x y e : Nat) : dark m x y e ≤ 314044 := by
  unfold dark
  repeat' first | split | decide

theorem vanish (m x y e : Nat) (h : 6<m) :
    pale m x y e=0 ∧ dark m x y e=0 := by
  simp [pale,dark,show m≠2 by omega,show m≠3 by omega,
    show m≠4 by omega,show m≠5 by omega,show m≠6 by omega]

end Ternary.LobeliaRates
