import Ternary.SurgeSink

namespace Ternary.Surge
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot
open scoped Classical
set_option maxHeartbeats 4000000

variable {L : List (Box 6)}

open Mixed

private theorem spectrum (v : Visible L) (h : Double L) (y : Window 5) (j : Fin 5) :
    field L j.succ (none,y) % 2 = 1 ↔ allAt j (count B) y = 6 := by
  have a := Corner.line_mod h (none,y) j.succ
  have m : 6 ≤ allAt j (count B) y ∨ field L j.succ (none,y) % 2 = 0 := by
    by_cases o : field L j.succ (none,y) % 2 = 1
    · have b := odd_line_mass h (none,y) j.succ o
      change 6 ≤ count L (none,put y j none) + (count L (none,put y j (some 0)) +
        count L (none,put y j (some 1)) + count L (none,put y j (some 2))) at b
      rw [v.marks,v.marks,v.marks,v.marks] at b
      exact Or.inl b
    right;omega
  change (count L (none,put y j none) + (count L (none,put y j (some 0)) +
    count L (none,put y j (some 1)) + count L (none,put y j (some 2)))) % 4 = _ at a
  rw [v.marks,v.marks,v.marks,v.marks] at a
  change allAt j (count B) y % 4 = _ at a
  have le : allAt j (count B) y ≤ 8 := by
    have := zero_or_two (put y j none)
    have := zero_or_two (put y j (some 0))
    have := zero_or_two (put y j (some 1))
    have := zero_or_two (put y j (some 2))
    rw [allAt,sum4,sum3];omega
  omega

theorem exactFlat (v : Visible L) (h : Double L) :
    census 1 1 (flat L) = 532 := by
  have f (y) : flat L y + mask U y = 1 := by
    by_cases a : mask U y = 1
    · obtain ⟨i,c⟩ := (exactMask y).mp a
      have o := (spectrum v h y i).mpr c
      rw [a,flat,ite_eq_right (fun b => by have := b.2 i;omega)]
    have r : mask U y = 0 := by
      have w : Foot.mask U y ≤ 1 := by unfold Foot.mask;cases U y <;> decide
      omega
    have e := (nesting y).1
    have b := (nesting y).2
    have z : trace L y = 0 := by
      rw [trace,v.marks,count_eq,fast];omega
    have k (j : Fin 5) : field L j.succ (none,y) % 2 = 0 := by
      have : field L j.succ (none,y) % 2 ≠ 1 :=
        fun w => a ((exactMask y).mpr ⟨j,(spectrum v h y j).mp w⟩)
      omega
    rw [r,flat,ite_eq_left ⟨z,k⟩]
  have a := congrArg (census 1 1) (funext f)
  rw [census_add,census_const,totals.2.1] at a;omega

theorem fullRefund (v : Visible L) (h : Double L) (w : Five L) :
    76608 ≤ profit L ∧ 532 ≤ census 1 1 (Junction.high L) ∧
    4*census 1 1 (Junction.bill L) + 54528 ≤ profit L + 48*census 1 1 (Junction.high L) := by
  have := flatFund h (Surge.terminal v h w)
  have := exactFlat v h
  have := Surge.six h w
  omega

end Ternary.Surge
