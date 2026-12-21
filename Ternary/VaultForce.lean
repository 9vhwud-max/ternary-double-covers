import Ternary.VaultMarks
import Ternary.VaultEcho

namespace Ternary.VaultEx
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open scoped Classical
set_option maxHeartbeats 4000000

theorem visible : oddSlice L 0 none = raw := by
  have noneLeft (i) (A : List (Box 5)) :
      oddSlice (layer (.omitOne i) A) 0 none = [] := by
    induction A with
    | nil => rfl
    | cons u t ih =>
      cases i using Fin.cases with
      | zero => exact ih
      | succ j =>
        rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> exact ih
  have ap (A B : List (Box 6)) : oddSlice (A++B) 0 none =
      oddSlice A 0 none ++ oddSlice B 0 none := by simp [oddSlice]
  simp only [L,ap,noneLeft,List.append_nil]
  rfl

theorem mono : ∀ t ∈ L, isPair t.1 = 0 → t.1 = .one 0 := by
  intro t m
  simp only [L,List.mem_append] at m
  rcases m with (((m|m)|m)|m)|m <;>
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m <;> simp [isPair]

open Purse
def sibling (w : Window 6) := axis w 0 = some 0
def slice (w : Window 6) := axis w 0 = none

theorem forced {A : List (Box 6)} (h : Double A) (v : oddSlice A 0 none = raw)
    (same : ∀ t ∈ A, isPair t.1 = 0 → t.1 = .one 0) :
    135 ≤ fund sibling (dark A) := by
  have side : fund sibling (dark A) = census 1 1 (fun w : Window 5 => dark A (some 0,w)) := by
    unfold sibling;rw [fund_eq,census]
    change census 1 1 (fun w : Window 5 => 1*0+1*(dark A (some 0,w)+0+0)) = _
    simp
  rw [side,←total135]
  apply census_mono;intro w
  unfold test;split
  · rename_i p
    have two : count A (none,w) = 2 := by
      change count A (extendAt w 0 none) = 2
      rw [←oddSlice_count,v];exact p.1
    have big := Vault.echo h same w two (Vault.echoParity h w (by rw [v];exact p.2))
    exact Nat.le_of_eq (ite_eq_left big).symm
  exact Nat.zero_le _

theorem emptyBank : fund slice (residue L) = 0 ∧ fund slice (dark L) = 0 := by
  have u (f : Window 6 → Nat) (n : ∀ w, slice w → f w = 0) : fund slice f = 0 := by
    have eq (w) : (if slice w then f w else 0) = 0 := by by_cases p : slice w <;> simp [p,n]
    rw [fund_eq,funext eq,census_const,Nat.zero_mul]
  constructor
  · apply u;intro w p
    have := quietSlice p
    change count L w - 2 - 2 = 0
    omega
  apply u;intro w p
  have := quietSlice p
  exact ite_eq_right (by omega)

end Ternary.VaultEx
