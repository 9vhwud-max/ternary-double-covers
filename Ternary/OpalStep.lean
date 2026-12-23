import Ternary.NovaScale

/-! Reuse the geometric dispersion inequality with any admissible starting
size and price (in units of 1/72). The slope increases by 12 per step. -/
namespace Ternary.OpalScale
open Lower Chart DawnMix NovaSlope
set_option maxHeartbeats 3000000

def Bill (T t r x W : Nat) : Prop := 72*W+3*(T*save t x) ≤ T*(r*x)
def Budget (T t r x W : Nat) : Prop := 72*W+3*(T*credit t x) ≤ T*((r+12)*x)

theorem carry {T t r x W : Nat} (hi : 2*x ≤ 3*t)
    (a : x ≤ t → Bill T t r x W)
    (b : Bill T (3*t) (r+12) (2*x) (2*W)) : Budget T t r x W := by
  unfold Budget
  by_cases l : x ≤ t
  · have e := a l
    unfold Bill at e
    rw [credit,ite_eq_left l,Nat.mul_add T (4*x),Nat.add_mul r,
      Nat.mul_add T (r*x),Nat.mul_left_comm T 12,Nat.mul_left_comm T 4];omega
  have s : save (3*t) (2*x) = 2*credit t x := by
    rw [credit,ite_eq_right l];unfold save;omega
  unfold Bill at b
  rw [s,Nat.mul_left_comm T 2,Nat.mul_left_comm (r+12) 2,Nat.mul_left_comm T 2] at b
  omega

theorem nextBill {T t r x W : Nat} (a : Bill T t r x W) :
    Bill T (3*t) (r+12) (2*x) (2*W) := by
  have v := Nat.mul_le_mul_left T (show save (3*t) (2*x) ≤ 8*x by unfold save;omega)
  rw [Nat.mul_left_comm T 8] at v
  unfold Bill at *
  rw [Nat.mul_left_comm (r+12) 2,Nat.mul_left_comm T 2,Nat.add_mul r,
      Nat.mul_add T (r*x),Nat.mul_left_comm T 12]
  omega

theorem combine (T n t b x y z w r V B X Y Z W : Nat)
    (lo : t ≤ n) (hi : 2*n ≤ 3*t) (e : x+y+z+w=2*n)
    (u : 3*b ≤ n) (a : x+b ≤ n) (c : y+b ≤ n) (d : z+b ≤ n) (g : w+b ≤ n)
    (f : V=B+(X+Y+Z)) (l : B ≤ W+T*b)
    (px : Budget T t r x X) (py : Budget T t r y Y)
    (pz : Budget T t r z Z) (pw : Budget T t r w W) :
    Bill (T*2) (3*t) (r+12) (2*n) (2*V) := by
  have h := Nat.mul_le_mul_left T (spread n t b x y z w lo hi e u a c d g)
  simp only [Nat.mul_add,Nat.mul_left_comm T 24] at h
  have E := congrArg (fun a => T*((r+12)*a)) e
  unfold Budget at *
  unfold Bill
  generalize r+12 = P at E px py pz pw ⊢
  simp only [Nat.mul_add,Nat.mul_left_comm P 2,Nat.mul_left_comm T 2] at E
  rw [Nat.mul_assoc T 2,Nat.mul_left_comm T 2,Nat.mul_assoc T 2,
    Nat.mul_left_comm T 2,Nat.mul_left_comm P 2,Nat.mul_left_comm T 2]
  omega

theorem scale (T r t c n b V B W w : Nat) (m X : Fin 3 → Nat)
    (lo : t ≤ c*n) (hi : 2*(c*n) ≤ 3*t) (e : w+sum3 m=2*n)
    (u : 3*b ≤ n) (a : w+b ≤ n) (q : ∀ j, m j+b ≤ n)
    (f : V=B+sum3 X) (l : B ≤ W+T*b)
    (p : Budget T t r (c*w) (c*W)) (child : ∀ j, Budget T t r (c*m j) (c*X j)) :
    Bill (T*2) (3*t) (r+12) (2*(c*n)) (2*(c*V)) := by
  have E := congrArg (c * ·) e
  have U := Nat.mul_le_mul_left c u
  have F := congrArg (c * ·) f
  have L := Nat.mul_le_mul_left c l
  have G := Nat.mul_le_mul_left c a
  have R (j) := Nat.mul_le_mul_left c (q j)
  simp only [sum3,Nat.mul_add,Nat.mul_left_comm c 2,Nat.mul_left_comm c 3,
    Nat.mul_left_comm c T] at E U F L G R
  exact combine T (c*n) t (c*b) _ _ _ _ r _ _ _ _ _ _ lo hi
    (Eq.trans (Nat.add_comm _ _) E) U (R 0) (R 1) (R 2) G F L (child 0) (child 1) (child 2) p

end Ternary.OpalScale
