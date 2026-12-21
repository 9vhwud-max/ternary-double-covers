import Ternary.VaultZero

namespace Ternary.VaultEx
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open scoped Classical
set_option maxHeartbeats 4000000

/-- Tests only the visible tail list, not the completion. -/
def test (w : Window 5) := if N w = 2 ∧ total raw (vol w) % 4 = 0 then 1 else 0

private theorem sky : census 1 1 (fun w : Window 4 => test (none,w)) = 45 := by
  decide +kernel

private theorem zero : census 1 1 (fun w : Window 4 => test (some 0,w)) = 14 := by
  decide +kernel

private theorem one : census 1 1 (fun w : Window 4 => test (some 1,w)) = 37 := by
  decide +kernel

private theorem two : census 1 1 (fun w : Window 4 => test (some 2,w)) = 39 := by
  decide +kernel

theorem total135 : census 1 1 test = 135 := by
  rw [census]
  simp only [Nat.one_mul,census_add,sky,zero,one,two]

end Ternary.VaultEx
