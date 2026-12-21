import Ternary.PrismUnion

namespace Ternary.Prism
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay
open scoped Classical
set_option maxHeartbeats 4000000

variable {n : Nat} {A : List (Box (n+1))}

/-- Only the visible multiset enters the score. -/
def activeTest (R : List (Box n)) (w : Window n) :=
  if count R w = 2 ∧ total R (vol w) % 4 = 0 then 1 else 0

def score (A : List (Box (n+1))) :=
  census 1 1 (activeTest (oddSlice A 0 none))

def Sink (A : List (Box (n+1))) := ∀ j : Fin n, ¬ changes A 0 j.succ

theorem siblings (h : Double A) (s : Sink A) (w : Window n) :
    2 * activeTest (oddSlice A 0 none) w ≤ sum3 fun k => dark A (some k,w) := by
  unfold activeTest;split
  · rename_i p
    have u := Vault.echoParity h w p.2
    have q : Quiet A 0 (none,w) := by
      intro j e _
      cases j using Fin.cases with
      | zero => exact False.elim (e rfl)
      | succ j => exact s j
    have c := (oddSlice_count A 0 w none).symm.trans p.1
    have e : extendAt w 0 none = (none,w) := by cases n <;> rfl
    rw [e] at c
    exact twoHeavy (d:=n+1) (i:=0) (x:=(none,w)) h u q c
  rw [Nat.mul_zero];exact Nat.zero_le _

noncomputable def wing (A : List (Box (n+1))) (k : Fin 3) :=
  census 1 1 (fun w : Window n => dark A (some k,w))

theorem anyPair (h : Double A) (s : Sink A) (i j : Fin 3) (e : i ≠ j) :
    score A ≤ wing A i + wing A j := by
  have line (w : Window n) : activeTest (oddSlice A 0 none) w ≤
      dark A (some i,w) + dark A (some j,w) := by
    have p := siblings h s w
    have cap (u : Fin 3) : dark A (some u,w) ≤ 1 := by unfold dark;split <;> decide
    have := cap 0
    have := cap 1
    have := cap 2
    simp only [sum3] at p
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl <;>
      rcases (by omega : j=0 ∨ j=1 ∨ j=2) with rfl|rfl|rfl <;> omega
  have a := census_mono 1 1 line
  rw [census_add] at a
  exact a

theorem allThree (h : Double A) (s : Sink A) :
    2*score A ≤ wing A 0 + wing A 1 + wing A 2 := by
  have a := census_mono 1 1 (siblings h s)
  simp only [sum3,census_add,census_mul] at a
  exact a

theorem scorePays (h : Double A) (w : Five A) (s : Sink A)
    (u : 4^(n+1) ≤ 35*score A) : 2^(n+1) < A.length := by
  have a : 2*score A ≤ census 1 1 (dark A) := by
    apply Nat.le_trans (allThree h s)
    conv => rhs;rw [census]
    simp only [Nat.one_mul,census_add,wing]
    omega
  exact close h w (payAll h w a (by omega))

theorem fixed {B : List (Box 6)} (v : Visible B) : score B = 135 := by
  have t : activeTest (oddSlice B 0 none) = VaultEx.test := by
    funext y
    unfold activeTest VaultEx.test VaultEx.N count
    have p : ∀ f : Box 5 → Nat, total (oddSlice B 0 none) f = total VaultEx.raw f := by
      intro f;exact reorder v f
    rw [p,p]
  rw [score,t];exact VaultEx.total135

theorem fixedPair {B : List (Box 6)} (v : Visible B) (h : Double B) (w : Five B)
    (i j : Fin 3) (e : i ≠ j) : 135 ≤ wing B i + wing B j := by
  rw [←fixed v]
  exact anyPair h (terminal v h w) i j e

end Ternary.Prism
