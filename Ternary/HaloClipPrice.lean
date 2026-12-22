import Ternary.HaloClipExcess

/-! The capped price applies to all marked occurrences, not just masks.
The aggregate test keeps the surpluses if they are available. -/
namespace Ternary.HaloClip
open Lower Chart DawnMix EmberPattern FlarePick GaleTie
set_option maxHeartbeats 3500000
variable {d : Nat} {A M : List (Box (d+3))}

def cap (A M : List (Box (d+3))) (x : Window d) :=
  3*min (qty A M x) 9 +
    2*(tax A first second third (tailVol x)+tax M first second third (tailVol x))

def net (A M : List (Box (d+3))) := 45*4^d - census 1 1 (cap A M)

theorem net_le_gap (A M : List (Box (d+3))) : net A M ≤ priceGap A M := by
  have s (x : Window d) : 45 ≤ cap A M x + localGap A M x := by
    unfold cap localGap;omega
  have t := census_mono 1 1 s
  rw [census_const,census_add,show 1+3*1=4 by rfl] at t
  unfold net priceGap;omega

theorem excessBound (lo : Floor (d+2)) (h : Mixed A M) :
    117*4^d+3*high 9 A M ≤ 15*(2^d*(A.length+M.length))+net A M := by
  have s (x : Window d) :
      cap A M x + 3*(qty A M x-9) ≤
      3*qty A M x + 2*(tax A first second third (tailVol x)+tax M first second third (tailVol x)) := by
    unfold cap;omega
  have a := census_mono 1 1 s
  rw [census_add,census_add,census_mul,census_mul,census_mul,census_add,quantity,
    taxTotal,taxTotal] at a
  have t := Nat.mul_le_mul_left (2^d) (FlareAtom.alphaBudget lo h)
  unfold net high
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]]
  have := show 45*(2^d*2^d) ≤ census 1 1 (cap A M) +
    (45*(2^d*2^d)-census 1 1 (cap A M)) by omega
  grind

theorem priced (lo : Floor (d+2)) (h : Mixed A M) (y : Nat) :
    213840*y*d*4^d ≤ 26880*y*d*2^d*(A.length+M.length) + 400*y*d*net A M +
      (80388*d+77952+25260*y*y)*4^d+5760*y*d*2^d*(rare A+rare M) := by
  have a := threshold lo h 9 y
  have := Nat.mul_le_mul_left (400*y*d) (excessBound lo h)
  grind

theorem beyondNet (lo : Floor (d+2)) (h : Mixed A M) (big : 5000000 ≤ d)
    (budget : 4*net A M ≤ 4^d) : 159*2^(d+3) < 160*(A.length+M.length) := by
  have a := priced lo h 4000
  have b := Nat.mul_le_mul_left (5760*4000*d*2^d) (rareBound h (by omega))
  have c := Nat.mul_le_mul_left (100*4000*d) budget
  have e := Nat.mul_le_mul_right (4^d) big
  have f := Nat.two_pow_pos d
  have := Nat.mul_pos f f
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at a c e
  rw [Nat.pow_add]
  apply Nat.lt_of_mul_lt_mul_left (a:=26880*4000*d*2^d)
  grind

theorem beyondPrice (lo : Floor (d+2)) (h : Mixed A M) (big : 5000000 ≤ d)
    (budget : 4*priceGap A M ≤ 4^d) : 159*2^(d+3) < 160*(A.length+M.length) :=
  beyondNet lo h big (Nat.le_trans (Nat.mul_le_mul_left _ (net_le_gap A M)) budget)

theorem highFour (lo : Floor (d+2)) (h : Mixed A M) (big : 5000000 ≤ d)
    (budget : 5*high 9 A M ≤ 4*4^d) : 497*2^(d+3) ≤ 500*(A.length+M.length) := by
  have a := threshold lo h 9 4000
  have b := Nat.mul_le_mul_left (1920*4000*d*2^d) (rareBound h (by omega))
  have c := Nat.mul_le_mul_left (80*4000*d) budget
  have e := Nat.mul_le_mul_right (4^d) big
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at a c e
  rw [Nat.pow_add]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6960*4000*d*2^d from
    Nat.mul_pos (by omega) (Nat.two_pow_pos d))
  grind

end Ternary.HaloClip
