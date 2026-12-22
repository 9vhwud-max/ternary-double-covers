import Ternary.NovaRate

/-! A two-segment induction with scale ratio 3/2, independent of the list size. -/
namespace Ternary.NovaSlope
open Lower Chart HaloAxis DawnMix KiteCore KiteFace
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000

def save (r x : Nat) := min (4*x) (8*r-8*x)
def credit (t x : Nat) := if x ≤ t then 4*x + save t x else 12*t-8*x

private theorem disperse (n t b x y z w : Nat)
    (lo : t ≤ n) (hi : 2*n ≤ 3*t) (e : x+y+z+w=2*n)
    (u : 3*b ≤ n) (a : x+b ≤ n) (c : y+b ≤ n) (d : z+b ≤ n) (g : w+b ≤ n) :
    24*b + (24*t-16*n) ≤ credit t x+credit t y+credit t z+credit t w := by
  unfold credit save
  split <;> split <;> split <;> split <;> omega

theorem spread (n t b x y z w : Nat)
    (lo : t ≤ n) (hi : 2*n ≤ 3*t) (e : x+y+z+w=2*n)
    (u : 3*b ≤ n) (a : x+b ≤ n) (c : y+b ≤ n) (d : z+b ≤ n) (g : w+b ≤ n) :
    24*b + save (3*t) (2*n) ≤ credit t x+credit t y+credit t z+credit t w := by
  have := disperse n t b x y z w lo hi e u a c d g
  unfold save;omega

def Price (T r k x W : Nat) : Prop :=
  24*W + T*save r x ≤ T*((4*k+25)*x)

theorem start (x : Nat) (s : x ≤ 10) :
    3*MintDual.basic x + 2*save 10 x ≤ 50*x :=
  (show ∀ i : Fin 11, 3*MintDual.basic i.val + 2*save 10 i.val ≤ 50*i.val by
     decide +kernel) ⟨x,by omega⟩

theorem transfer {T r k x W : Nat} (hi : 2*x ≤ 3*r)
    (a : x ≤ r → Price T r k x W)
    (b : Price T (3*r) (k+1) (2*x) (2*W)) :
    24*W + T*credit r x ≤ T*((4*(k+1)+25)*x) := by
  by_cases l : x ≤ r
  · have e := a l
    unfold Price at e
    rw [credit,ite_eq_left l,Nat.mul_add,show 4*(k+1)+25=4+(4*k+25) by omega,
      Nat.add_mul,Nat.mul_add T (4*x)];omega
  have s : save (3*r) (2*x) = 2*credit r x := by
    rw [credit,ite_eq_right l];unfold save;omega
  unfold Price at b
  rw [s,Nat.mul_left_comm T 2,Nat.mul_left_comm (4*(k+1)+25) 2,Nat.mul_left_comm T 2] at b
  omega

end Ternary.NovaSlope
