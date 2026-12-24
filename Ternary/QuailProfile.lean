import Ternary.QuailStrict
import Ternary.QuailOptimal

/-! An impossible nine-dimensional histogram and its exact ordered section totals. -/
namespace Ternary.Quail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096


open Joint

def up (d : Nat) (f : Nat → Nat) (k : Nat) := (d-k)*f k + 2*k*f (k-1)

def dot9 (p : Nat → Nat) :=
  0*p 0 + 3*p 1 + 24*p 2 + 20*p 3 +
  110*p 4 + 81*p 5 + 119*p 6 + 124*p 7 + 8*p 8 + 18*p 9

def dot8 (p : Nat → Nat) :=
  6*p 0 + 120*p 1 + 288*p 2 + 1000*p 3 +
  1360*p 4 + 1752*p 5 + 2093*p 6 + 376*p 7 + 332*p 8

theorem descend8 (p : Nat → Nat) : dot9 (up 9 p) = dot8 p := by
  unfold dot9 up dot8; simp only [Nat.reduceSub]; omega

def dot7 (p : Nat → Nat) :=
  288*p 0 + 1992*p 1 + 7728*p 2 + 15880*p 3 +
  22960*p 4 + 30372*p 5 + 9450*p 6 + 5688*p 7

theorem descend7 (p : Nat → Nat) : dot8 (up 8 p) = dot7 p := by
  unfold dot8 up dot7; simp only [Nat.reduceSub]; omega

def dot6 (p : Nat → Nat) :=
  6000*p 0 + 42864*p 1 + 133920*p 2 + 247200*p 3 +
  372600*p 4 + 174144*p 5 + 89082*p 6

theorem descend6 (p : Nat → Nat) : dot7 (up 7 p) = dot6 p := by
  unfold dot7 up dot6; simp only [Nat.reduceSub]; omega

def dot5 (p : Nat → Nat) :=
  121728*p 0 + 750000*p 1 + 2018880*p 2 + 3722400*p 3 +
  2486640*p 4 + 1243128*p 5

theorem descend5 (p : Nat → Nat) : dot6 (up 6 p) = dot5 p := by
  unfold dot6 up dot5; simp only [Nat.reduceSub]; omega

def rise (p : Nat → Nat) := up 9 (up 8 (up 7 (up 6 p)))

theorem descend (p : Nat → Nat) : dot9 (rise p) = dot5 p := by
  rw [rise,descend8,descend7,descend6,descend5]

theorem mass :
    dot9 (fun _ => 1) = 507 ∧ dot9 (fun k => 2^k) = 2*3^9 ∧
    dot8 (fun _ => 1) = 7327 ∧ dot7 (fun _ => 1) = 94358 ∧
    dot6 (fun _ => 1) = 1065810 ∧ dot5 (fun _ => 1) = 10342776 := by decide +kernel

theorem impossible {L : List (Box 9)} (h : Double L)
    (e : ∀ p : Nat → Nat, total L (fun b => p (pairs b)) = dot9 p) : False := by
  have t (i) : C L i = dot9 (fun k => if k=i then 1 else 0) :=
    e (fun k => if k=i then 1 else 0)
  have q := nine h ((t 0).trans (by decide)) ((t 1).trans (by decide))
  rw [t 2,t 3] at q
  exact absurd q (by decide)

end Ternary.Quail
