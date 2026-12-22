import Ternary.GaleGeneral
import Ternary.GaleLift

/-! Verifiable prefix costs for the unrestricted covariance estimate. -/
namespace Ternary.Gale
open Lower Chart DawnMix EmberPattern FlarePick GaleTie FlareAtom SupportCode
set_option maxHeartbeats 2400000
variable {d : Nat} {A S M : List (Box (d+3))}

def marginal (S : List (Box (d+3))) := total S (fun b => prefixSize b-2)
def premium (S : List (Box (d+3))) (x : Window d) :=
  total S (fun b => (prefixSize b-2) * (tailVol x b%2))

theorem extra (S : List (Box (d+3))) (x : Window d) :
    coins S x ≤ 2*data x S + premium S x := by
  have a : coins S x = total S (fun r => prefixSize r * (tailVol x r % 2)) := by
    unfold coins low
    induction S with
    | nil => rfl
    | cons r S ih =>
      have w : arr (r::S) first second third (fun r => tailVol x r % 2) =
        fun i j k => Flare.block (first r) (second r) (third r) (tailVol x r) i j k % 2 +
          arr S first second third (fun r => tailVol x r % 2) i j k := by
        funext i j k
        have hh (s : Side) (i : I) : s.hit i = 0 ∨ s.hit i = 1 := by
          cases s with
          | one a | omitOne a => revert i a;decide
        rcases hh (first r) i with v|v <;> rcases hh (second r) j with w|w <;>
          rcases hh (third r) k with y|y <;> simp [arr,Flare.block,v,w,y]
      rw [w,cubeAdd,ih,total_cons]
      exact congrArg (· + _) (Flare.oddBlock (first r) (second r) (third r) (tailVol x r))
  rw [a]
  clear a
  unfold data marked premium
  induction S with
  | nil => exact Nat.le_refl _
  | cons b S ih =>
    simp only [total_cons]
    rcases Nat.mod_two_eq_zero_or_one (tailVol x b) with w|w <;> simp only [w] <;> omega

theorem shortBound (h : Mixed (A++S) M) (p : Pairs A) :
    2*shortage (A++S) M ≤ 2^d*(Gale.marginal S + tailBill S) := by
  have localB (x : Window d) : 2*(7-qty (A++S) M x) ≤ premium S x + 2*unitLeft S x := by
    have a := (FlareAtom.window h p x).1
    have b := extra S x
    have c : bitLeft M x ≤ marked M (tailVol x) := (splitCost M x).2.1
    have t : qty (A++S) M x = data x A + data x S + marked M (tailVol x) := by
      simp [qty,data,marked,total]
    omega
  have j : census 1 1 (premium S) = 2^d*Gale.marginal S := by
    unfold premium Gale.marginal
    clear localB h
    induction S with
    | nil => simp [census_const]
    | cons b S ih =>
      simp only [total_cons,census_add,census_mul]
      have w : census 1 1 (fun x => tailVol x b%2) = 2^d := odd_count (tail b)
      rw [w,ih,Nat.mul_add];ac_rfl
  have r := census_mono 1 1 localB
  have u : 2*census 1 1 (unitLeft S) = 2^d*tailBill S := collected S _
  rw [census_mul,census_add,j,census_mul,u,←Nat.mul_add] at r
  exact r

theorem unrestricted (lo : Floor (d+2)) (h : Mixed A M) (big : 65536 ≤ d)
    (budget : shortage A M ≤ 4^d) :
    391*2^d ≤ 50*(A.length+M.length) := by
  have a := general lo h 1200
  have b := Nat.mul_le_mul_left (200*d*2^d) (rareBound h (by omega))
  have c := Nat.mul_le_mul_left (2400*d) budget
  have e := Nat.mul_le_mul_right (4^d) big
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at a c e
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 768*d*2^d from
    Nat.mul_pos (by omega) (Nat.two_pow_pos d))
  grind

theorem exterior (lo : Floor (d+2)) (h : Mixed (A++S) M) (p : Pairs A)
    (big : 65536 ≤ d) (budget : Gale.marginal S + tailBill S ≤ 2*2^d) :
    391*2^d ≤ 50*((A++S).length+M.length) := by
  apply unrestricted lo h big
  have w := Nat.le_trans (shortBound h p) (Nat.mul_le_mul_left _ budget)
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]]
  grind

end Ternary.Gale
