import Ternary.FulmarMask

/-! The total head price and its exact quadratic correction. -/
namespace Ternary.Fulmar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore
variable {j d : Nat} {L : List (Box j)} {c : Window j}

def gross (j k : Nat) :=
  census 1 1 (d:=j) (fun c => price (k+stars c))

theorem gross_step (j k : Nat) :
    gross (j+1) k = gross j (k+1)+3*gross j k := by
  unfold gross
  rw [census,←census_mul,←census_add]
  apply congrArg
  funext c
  simp only [stars,ite_true,reduceCtorEq,ite_false,Nat.one_mul]
  rw [show k+(stars c+1)=k+1+stars c by omega]
  omega

def changeZ (n k : Int) := 4*(17*k-k^2)+4*(k-8)*n-n*(n-1)

theorem change_step (n k : Int) :
    2*changeZ (n+1) k = 3*changeZ n k-changeZ n (k+1) := by
  unfold changeZ; grind

theorem gross_eq {j k : Nat} (h : k+j≤21) :
    4*(gross j k : Int) =
      288*4^j + (-1)^k*2^j*changeZ j k := by
  induction j generalizing k with
  | zero =>
    change 4*(price (k+0) : Int)=_
    rw [Nat.add_zero,price_cast (k:=k) h]
    unfold wave changeZ
    grind
  | succ j ih =>
    rw [gross_step]
    have ht := ih (k:=k) (by omega)
    have hu := ih (k:=k+1) (by omega)
    rw [Int.pow_succ (-1),Int.natCast_add,Int.natCast_one] at hu
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_add,Int.natCast_one,Int.pow_succ,
      Int.pow_succ 2]
    have hx := congrArg (fun t => (-1 : Int)^k * 2^j * t) (change_step j k)
    grind

theorem gross_zero (hj : j≤21) :
    4*gross j 0 + j*(j+31)*2^j = 288*2^j*2^j := by
  have ht := gross_eq (j:=j) (k:=0) (by omega)
  rw [show (4:Int)^j=2^j*2^j by rw [←Int.mul_pow]; rfl] at ht
  unfold changeZ at ht
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
  grind

end Ternary.Fulmar
