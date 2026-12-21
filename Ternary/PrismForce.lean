import Ternary.PrismGraph

namespace Ternary.Prism
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay
open scoped Classical
set_option maxHeartbeats 350000

variable {L : List (Box 6)}
open VaultEx

private theorem ok {Q : Prop} [Decidable Q] (p : (if Q then (1:Nat) else 0) = 1) : Q := by
  split at p
  · assumption
  exact False.elim ((by decide : (0:Nat)≠1) p)

theorem forcedPair (v : Visible L) (h : Double L) (w : Five L) (a : Window 5)
    (p : VaultEx.test a = 1) : 2 ≤ sum3 fun c => dark L (some c,a) := by
  have t : VaultEx.N a = 2 ∧ total VaultEx.raw (vol a) % 4 = 0 := by
    exact ok (Q:=VaultEx.N a = 2 ∧ total VaultEx.raw (vol a) % 4 = 0) p
  have s : Quiet L 0 (none,a) := by
    intro j n _
    cases j using Fin.cases with
    | zero => exact False.elim (n rfl)
    | succ j => exact terminal v h w j
  have m : count L (none,a) = 2 := (v.marks a).trans t.1
  exact twoHeavy (d:=6) (x:=(none,a)) (i:=0) h ((v.flip h a).mpr t.2) s m

theorem coloured (v : Visible L) (h : Double L) (w : Five L) :
    270 ≤ fund (fun y => ¬VaultEx.slice y) (dark L) := by
  have t (a : Window 5) : 2*VaultEx.test a ≤ sum3 fun c => dark L (some c,a) := by
    by_cases p : VaultEx.test a = 1
    · rw [p];exact forcedPair v h w a p
    have z : VaultEx.test a = 0 := by
      have one (u : Nat) (le : u ≤ 1) (no : u ≠ 1) : u = 0 := by omega
      apply one _ _ p
      unfold VaultEx.test;split <;> decide
    rw [z,Nat.mul_zero];exact Nat.zero_le _
  have u := census_mono 1 1 t
  rw [census_mul,total135] at u
  unfold VaultEx.slice;rw [fund_eq,census]
  change 270 ≤ census 1 1 (fun a : Window 5 => 1 * 0 + 1 * (dark L (some 0,a) +
    dark L (some 1,a) + dark L (some 2,a)))
  simpa only [Nat.one_mul,Nat.zero_add,sum3] using u

theorem blank (v : Visible L) : fund VaultEx.slice (dark L) = 0 := by
  have q (y : Window 6) : (if VaultEx.slice y then dark L y else 0) = 0 := by
    split
    · rename_i a
      have z : count L y ≤ 2 := by
        have e : y = (none,y.2) := Prod.ext a rfl
        rw [e,v.marks];exact VaultEx.light _
      exact ite_eq_right (by omega)
    rfl
  rw [fund_eq,funext q,census_const,Nat.zero_mul]

theorem outside (v : Visible L) :
    census 1 1 (dark L) = fund (fun y => ¬VaultEx.slice y) (dark L) := by
  have a := VaultEx.cut VaultEx.slice (dark L)
  rw [blank v,Nat.zero_add] at a;exact a.symm

theorem dichotomy (v : Visible L) (h : Double L) :
    270 ≤ fund (fun y => ¬VaultEx.slice y) (dark L) ∨ ∃ j, 6 ≤ sumI (component L j) := by
  by_cases w : Five L
  · exact .inl (coloured v h w)
  right;apply Classical.byContradiction;intro n
  apply w;intro j
  have u : ¬6 ≤ sumI (component L j) := fun a => n ⟨j,a⟩
  omega

end Ternary.Prism
