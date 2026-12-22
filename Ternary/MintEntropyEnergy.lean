import Ternary.MintEntropyPrice

namespace Ternary.MintEntropy
open Lower Chart DawnMix LimeEnergy
set_option maxHeartbeats 3600000
variable {D : Nat} {A M : List (Box D)}

private theorem switch (x m n : Nat) : (x^m)^n = (x^n)^m := by
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm m]

private theorem radius (D r k u t : Nat) (a : 3*r ≤ D)
    (b : 2*k ≤ 3*r) (c : 5*(t+u)+8*r ≤ 5*D)
    (d : 15*(t+2*u) ≤ 41*r+45) :
    2^k ≤ 3^r ∧ 2^t * 2^u * 3^r ≤ 2^D ∧ 2^t*2^u*2^u ≤ 64*choose D r := by
  refine ⟨?_,?_,?_⟩
  · apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
    rw [switch 2 k,←Nat.pow_mul,switch 3 r]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) b)
      (by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _)
  · apply (Nat.pow_le_pow_iff_left (n:=5) (by decide)).mp
    rw [←Nat.pow_add,Nat.mul_pow,switch 3 r,switch 2 (t+u),←Nat.pow_mul,
      switch 2 D,←Nat.pow_mul 2 5 D]
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) c)
    rw [Nat.pow_add,Nat.pow_mul 2 8]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  rw [←Nat.pow_add,←Nat.pow_add,show t+u+u=t+2*u by omega]
  have z : (2^(t+2*u)*3^r)^15 ≤ (8*20^r)^15 := by
    rw [Nat.mul_pow,Nat.mul_pow,switch 3 r,switch 20 r,switch 2 (t+2*u),←Nat.pow_mul]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) d))
    rw [Nat.pow_add,Nat.pow_mul 2 41,Nat.mul_comm _ (2^45),Nat.mul_assoc,
      ←Nat.mul_pow,show (2:Nat)^45=8^15 by decide]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have p := (Nat.pow_le_pow_iff_left (n:=15) (by decide)).mp z
  have := Nat.mul_le_mul_left 8 (binom D r a)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (3:Nat)^r from Nat.pow_pos (by decide))
  grind

private theorem linear (j : Nat) (p : 8 ≤ j) : 27*(j+1) ≤ 2^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases u : j=7
    · subst j;decide
    rw [Nat.pow_succ]
    have := ih (by omega)
    omega

def Route (D k u t r : Nat) := 3*r ≤ D ∧ 2*k ≤ 3*r ∧ 5*(t+u)+8*r ≤ 5*D ∧
    15*(t+2*u) ≤ 41*r+45 ∧ u+1 ≤ D ∧ k+8 ≤ u ∧ 3*k ≤ 27*(u-k+1)

theorem transfer (h : Mixed A M) (p : A.length+M.length ≤ 2^D)
    {k u t r : Nat} (s : A.length ≤ 2^k) (q : Route D k u t r) :
    2^t*Iris.energy (A++M) ≤ (2^t+32)*(A.length+M.length)^2 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := q
  obtain ⟨w,x,y⟩ := radius D r k u t a b c d
  apply energy h k s p (2^t) (2^u) r _ (Nat.le_trans s w) x y
  · rw [Nat.mul_comm,←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) e
  · have : 0 < 2^t*2^u*2^u :=
      Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
    omega
  have l := Nat.mul_le_mul (Nat.le_trans g (linear _ (by omega))) s
  rw [←Nat.pow_add,Nat.sub_add_cancel (by omega : k ≤ u)] at l
  exact l

theorem wide (h : Mixed A M) (p : A.length+M.length ≤ 2^D)
    (big : 180 ≤ D) (s : A.length ≤ 2^(2*D/5)) :
    2^(D/45)*Iris.energy (A++M) ≤ (2^(D/45)+32)*(A.length+M.length)^2 :=
  transfer h p (u:=4*D/9) (r:=D/3) s (by unfold Route;omega)

theorem third (h : Mixed A M) (p : A.length+M.length ≤ 2^D)
    (big : 120 ≤ D) (s : A.length ≤ 2^(D/3)) :
    2^(D/15)*Iris.energy (A++M) ≤ (2^(D/15)+32)*(A.length+M.length)^2 :=
  transfer h p (u:=2*D/5) (r:=D/3) s (by unfold Route;omega)

theorem fast (h : Mixed A M) (p : A.length+M.length ≤ 2^D)
    (big : 227 ≤ D) (s : A.length ≤ 2^(D/5)) :
    2^(5*D/17)*Iris.energy (A++M) ≤ (2^(5*D/17)+32)*(A.length+M.length)^2 :=
  transfer h p (u:=4*D/17) (r:=5*D/17) s (by unfold Route;omega)

theorem projected {d : Nat} {X Y : List (Box (d+3))}
    (h : Mixed X Y) (p : X.length+Y.length ≤ 2^(d+3))
    {k u t r : Nat} (s : X.length ≤ 2^k) (q : Route (d+3) k u t r)
    (i : Fin (d+3)) (j : Fin (d+2)) (l : Fin (d+1)) :
    2^t*Iris.energy (Iris.project (X++Y) i j l) ≤ (2^t+32)*(X.length+Y.length)^2 :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Iris.sandwich _ i j l).1) (transfer h p s q)

theorem retained {d : Nat} {X Y W R L : List (Box (d+3))}
    (h : Mixed X Y) (p : X.length+Y.length ≤ 2^(d+3))
    {k u t r : Nat} (s : X.length ≤ 2^k) (q : Route (d+3) k u t r)
    (peel : Jade.Peel Y W R L) (c : Nat) (keep : X.length+Y.length ≤ c*W.length) :
    2^t*HaloClip.overlapMass W [] ≤ (2^t+32)*c^2*W.length^2 := by
  have a := Nat.le_trans (peel.bounds (A:=X)).2 (Iris.prefixMass X Y).1
  have z := Nat.le_trans (Nat.mul_le_mul_left _ a) (transfer h p s q)
  rw [Nat.mul_assoc _ (c^2),←Nat.mul_pow]
  exact Nat.le_trans z (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left keep 2))

end Ternary.MintEntropy
