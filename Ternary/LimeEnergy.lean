import Ternary.LimeEnergyCost

/-! Explicit exponent trade-offs. No optimality or lower-dimensional
assumption is needed, and all projections are controlled at once. -/
namespace Ternary.LimeEnergy
open Lower Chart DawnMix
set_option maxHeartbeats 3500000
variable {d : Nat} {A M : List (Box d)}

private theorem low (d r a : Nat) (h : 3*r ≤ d) (l : 15*a ≤ 41*r+45) :
    2^a ≤ 64*choose d r := by
  have e : 2^a * 3^r ≤ 8 * 20^r := by
    apply (Nat.pow_le_pow_iff_left (n:=15) (by decide)).mp
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul 3,Nat.mul_comm a,
        Nat.mul_comm r 15,Nat.pow_mul 3,←Nat.pow_mul 20,Nat.mul_comm r 15,Nat.pow_mul 20]
    have p := Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) l
    rw [Nat.pow_add,Nat.pow_mul 2 41,Nat.mul_comm _ (2^45)] at p
    have t := Nat.pow_le_pow_left (show (2:Nat)^41*3^15 ≤ 20^15 by decide) r
    rw [Nat.mul_pow] at t
    have u := Nat.mul_le_mul_right ((3^15)^r) p
    rw [Nat.mul_assoc] at u
    rw [show (8:Nat)^15=2^45 by decide]
    exact Nat.le_trans u (Nat.mul_le_mul_left (2^45) t)
  have v := Nat.mul_le_mul_left 8 (binom d r h)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (3:Nat)^r from Nat.pow_pos (by decide))
  grind

private theorem high (d r a : Nat) (l : 5*a+8*r ≤ 5*d) :
    2^a * 3^r ≤ 2^d := by
  apply (Nat.pow_le_pow_iff_left (n:=5) (by decide)).mp
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul 3,Nat.mul_comm a,Nat.mul_comm r,
    Nat.pow_mul 3,←Nat.pow_mul 2 d,Nat.mul_comm d]
  have t := Nat.pow_le_pow_left (show (3:Nat)^5 ≤ 2^8 by decide) r
  rw [←Nat.pow_mul 2] at t
  have p := Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) l
  rw [Nat.pow_add] at p
  exact Nat.le_trans (Nat.mul_le_mul_left _ t) p

private theorem volume (r a : Nat) (l : 2*a ≤ 3*r) : 2^a ≤ 3^r := by
  apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
  rw [←Nat.pow_mul,Nat.mul_comm,←Nat.pow_mul 3,Nat.mul_comm r,Nat.pow_mul 3]
  have f := Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) l
  rw [Nat.pow_mul 2 3] at f
  exact Nat.le_trans f (Nat.pow_le_pow_left (by decide) _)

def Range (d r l t : Nat) := 3*r ≤ d ∧ 2*l+1 ≤ d ∧ 2*l ≤ 3*r ∧
    5*(t+2*l)+8*r ≤ 5*d ∧ 15*(t+4*l) ≤ 41*r+45

theorem trade (h : Mixed A M) (p : A.length+M.length ≤ 2^d)
    {r l t : Nat} (v : Range d r l t) (few : A.length ≤ 2^l) :
    2^t*Iris.energy (A++M) ≤ (2^t+32)*(A.length+M.length)^2 := by
  unfold Range at v
  have a := Nat.mul_le_mul few few
  rw [←Nat.pow_add,show l+l=2*l by omega] at a
  have y : 2^t*2^(2*l)*2^(2*l) ≤ 64*choose d r := by
    rw [←Nat.pow_add,←Nat.pow_add];exact low _ _ _ (by omega) (by omega)
  refine energy h p (2^t) (2^(2*l)) r a ?_ (Nat.le_trans few (volume r l (by omega))) ?_ y ?_
  · rw [Nat.mul_comm,←Nat.pow_succ];exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [←Nat.pow_add];exact high _ _ _ (by omega)
  have k : 0 < 2^t*2^(2*l)*2^(2*l) := Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  omega

theorem wide (h : Mixed A M) (p : A.length+M.length ≤ 2^d) (big : 1 ≤ d)
    (few : A.length ≤ 2^(2*d/9)) :
    2^(d/45)*Iris.energy (A++M) ≤ (2^(d/45)+32)*(A.length+M.length)^2 :=
  trade h p (r:=d/3) (by unfold Range;omega) few

theorem fifth (h : Mixed A M) (p : A.length+M.length ≤ 2^d) (big : 1 ≤ d)
    (few : A.length ≤ 2^(d/5)) :
    2^(d/15)*Iris.energy (A++M) ≤ (2^(d/15)+32)*(A.length+M.length)^2 :=
  trade h p (r:=d/3) (by unfold Range;omega) few

theorem fast (h : Mixed A M) (p : A.length+M.length ≤ 2^d) (big : 1 ≤ d)
    (few : A.length ≤ 2^(2*d/17)) :
    2^(5*d/17)*Iris.energy (A++M) ≤ (2^(5*d/17)+32)*(A.length+M.length)^2 :=
  trade h p (r:=5*d/17) (by unfold Range;omega) few

variable {X Y W R N : List (Box (d+3))}

theorem projected (h : Mixed X Y) (p : X.length+Y.length ≤ 2^(d+3))
    {r l t : Nat} (v : Range (d+3) r l t) (few : X.length ≤ 2^l)
    (i : Fin (d+3)) (j : Fin (d+2)) (k : Fin (d+1)) :
    2^t*Iris.energy (Iris.project (X++Y) i j k) ≤ (2^t+32)*(X.length+Y.length)^2 :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Iris.sandwich _ i j k).1) (trade h p v few)

theorem stable (h : Mixed X Y) (p : X.length+Y.length ≤ 2^(d+3))
    {r l t : Nat} (v : Range (d+3) r l t) (few : X.length ≤ 2^l)
    (u : Jade.Peel Y W R N) (c : Nat) (kept : X.length+Y.length ≤ c*W.length) :
    2^t*HaloClip.overlapMass W [] ≤ (2^t+32)*c^2*W.length^2 := by
  have a := Nat.le_trans (u.bounds (A:=X)).2 (Iris.prefixMass X Y).1
  have z := Nat.le_trans (Nat.mul_le_mul_left _ a) (trade h p v few)
  rw [Nat.mul_assoc _ (c^2),←Nat.mul_pow]
  exact Nat.le_trans z (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left kept 2))

end Ternary.LimeEnergy
