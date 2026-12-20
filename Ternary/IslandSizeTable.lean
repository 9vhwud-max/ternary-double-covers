import Ternary.Basic

/-! Three-point axis-line capacity, verified for 0 through 43 points.
The table is stored one byte per entry, least significant byte first.
The proof only requires an upper bound, not attainability. -/
namespace Ternary.Active.Refine.SmallGrid

def capacity (n : Nat) : Nat :=
  (0x2b2a2827272524242221201e1d1d1c1b1b1816141311100f0f0d0c0b0b090808070606040302020101000000 >>> (8*n)) &&& 255

def through (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n+1 => through f n && f (n+1)

theorem extract {f : Nat → Bool} {n : Nat} (h : through f n = true)
    (i : Nat) (hi : i ≤ n) : f i = true := by
  induction n with
  | zero =>
    have : i=0 := by omega
    subst i; exact h
  | succ n ih =>
    rw [through,Bool.and_eq_true] at h
    by_cases e : i=n+1
    · rw [e]; exact h.2
    exact ih h.1 (by omega)

private def test (a b c d : Nat) : Bool :=
  decide (capacity a + capacity b + capacity c + capacity d +
    min ((a+b+c+d)/3) (min ((b+c+d)/2) (c+d)) ≤ capacity (a+b+c+d))

private def grid : Bool :=
  through (fun a =>
    through (fun b =>
      through (fun c =>
        through (test a b c) (min c (43-(a+b+c))))
        (min b (43-(a+b))))
      (min a (43-a))) 43

set_option maxHeartbeats 1200000 in
private theorem checked : grid = true := by decide +kernel

theorem combine {a b c d t : Nat} (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c)
    (small : a+b+c+d ≤ 43)
    (all : 3*t ≤ a+b+c+d) (three : 2*t ≤ b+c+d) (two : t ≤ c+d) :
    capacity a+capacity b+capacity c+capacity d+t ≤ capacity (a+b+c+d) := by
  have p := extract checked a (by omega)
  have q := extract p b (by omega)
  have r := extract q c (by omega)
  have s := extract r d (by omega)
  unfold test at s
  have k := of_decide_eq_true s
  omega

theorem linear {n : Nat} (h : n ≤ 43) : capacity n ≤ n := by
  have all : through (fun t => decide (capacity t ≤ t)) 43 = true := by decide +kernel
  exact of_decide_eq_true (extract all n h)

end Ternary.Active.Refine.SmallGrid
