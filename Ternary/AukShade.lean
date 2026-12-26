import Ternary.AukBlock

/-! Counts of marks and double omissions on an all-pair plane. -/
namespace Ternary.Auk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine


def allow (x z : Ink) : Nat := if x=z then 0 else 1
def pinAt (x z : Ink) : Nat := if x=z then 1 else 0

theorem allow_sum (x : Ink) : sum3 (allow x) = 2 := by
  revert x; decide

variable {α : Type}

def shade (l : List α) (w : α → Nat) (u : α → Ink) (a : Ink) :=
  total l (fun v => w v * allow (u v) a)

theorem shade_sum (l : List α) (w : α → Nat) (u : α → Ink) :
    sum3 (shade l w u) = 2*total l w := by
  rw [show shade l w u = (fun a => total l (fun v => w v * allow (u v) a)) from rfl,
      total3 l (fun a v => w v * allow (u v) a)]
  have he (v : α) : sum3 (fun a => w v * allow (u v) a) = 2*w v := by
    have h := allow_sum (u v)
    simp only [sum3,←Nat.mul_add] at h ⊢
    rw [h,Nat.mul_comm]
  simp only [he,total_scale]

theorem shade_le (l : List α) (w : α → Nat) (u : α → Ink) (a : Ink) :
    shade l w u a ≤ total l w := by
  apply total_le
  intro v _
  unfold allow
  split <;> simp

def pairs2 (l : List α) (w : α → Nat) (u v : α → Ink) (a b : Ink) :=
  total l (fun e => w e * allow (u e) a * allow (v e) b)

def omitted (l : List α) (w : α → Nat) (u v : α → Ink) (a b : Ink) :=
  total l (fun e => w e * pinAt (u e) a * pinAt (v e) b)

theorem overlap2 (l : List α) (w : α → Nat) (u v : α → Ink) (a b : Ink) :
    omitted l w u v a b + shade l w u a + shade l w v b =
      total l w + pairs2 l w u v a b := by
  unfold omitted shade pairs2
  rw [←total_plus,←total_plus,←total_plus]
  apply congrArg; funext e
  by_cases h : u e=a <;> by_cases k : v e=b <;> simp [pinAt,allow,h,k]

theorem sum_row (l : List α) (w : α → Nat) (u v : α → Ink) (a : Ink) :
    sum3 (pairs2 l w u v a) = 2*shade l w u a :=
  shade_sum l (fun e => w e * allow (u e) a) v

theorem pairs2_comm (l : List α) (w : α → Nat) (u v : α → Ink) (a b : Ink) :
    pairs2 l w u v a b = pairs2 l w v u b a := by
  unfold pairs2
  apply congrArg; funext e; ac_rfl

theorem pairs2_le (l : List α) (w : α → Nat) (u v : α → Ink) (a b : Ink) :
    pairs2 l w u v a b ≤ shade l w u a :=
  shade_le l (fun e => w e * allow (u e) a) v b

end Ternary.Auk
