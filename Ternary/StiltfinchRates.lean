import Ternary.StiltfinchTags

/-! Local weights for the distinguished direction. -/
namespace Ternary.Stiltfinch
open Lower Chart
set_option maxHeartbeats 6250000
set_option maxRecDepth 6256

open Auk Eider Blackcap Cassowary


def pale (m x y e : Nat) : Nat :=
  if m=2 then if x=2 then if y=2 then 46796 else 0 else 0 else
  if m=3 then if x=2 then if y=3 then 233470 else 0 else 0 else
  if m=4 then if x=2 then if y=2 then 135914 else if y=3 then 223261 else if y=4 then 338823 else 0 else
    if x=3 then if y=3 then 5267 else 0 else
    0 else
  if m=5 then if x=2 then if y=4 then if e=1 then 395458 else 0 else if y=5 then if e=1 then 424528 else 0 else 0 else
    if x=3 then if y=3 then if e=0 then 286223 else 0 else if y=4 then if e=0 then 7024 else if e=1 then 382578 else 0 else 0 else
    0 else
  if m=6 then if x=2 then if y=2 then 242454 else if y=3 then 146463 else if y=4 then 121227 else if y=5 then 10687 else if y=6 then 169839 else 0 else
    if x=3 then if y=3 then 24172 else if y=4 then 32405 else if y=5 then 82792 else 0 else
    0 else
  0

def dark (m x y e : Nat) : Nat :=
  if m=4 then if x=4 then if y=4 then if e=2 then 299760 else if e=3 then 153190 else if e=5 then 113028 else 0 else 0 else 0 else
  if m=5 then if x=4 then if y=4 then 493300 else if y=5 then 21430 else 0 else 0 else
  if m=6 then if x=4 then if y=4 then 177840 else if y=5 then 42560 else if y=6 then 97790 else 0 else
    if x=5 then if y=5 then 37654 else 0 else
    0 else
  0

theorem pale_cap (m x y e : Nat) : pale m x y e ≤ 424528 := by
  unfold pale
  repeat' first | split | decide

theorem dark_cap (m x y e : Nat) : dark m x y e ≤ 493300 := by
  unfold dark
  repeat' first | split | decide

theorem vanish (m x y e : Nat) (h : 6<m) :
    pale m x y e=0 ∧ dark m x y e=0 := by
  simp [pale,dark,show m≠2 by omega,show m≠3 by omega,
    show m≠4 by omega,show m≠5 by omega,show m≠6 by omega]

end Ternary.Stiltfinch
