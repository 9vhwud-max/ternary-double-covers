import Ternary.NovaScale

/-! Consequences for arbitrary mixed covers, without minimality assumptions. -/
namespace Ternary.NovaSlope
open Lower Chart HaloAxis HaloLiftAxis DawnMix
set_option maxHeartbeats 3600000

theorem deficit {D : Nat} {A M : List (Box D)} (h : Mixed A M)
    (k g : Nat) (size : 2^k*A.length ≤ 10*3^k) (gap : A.length+M.length+g ≤ 2^D) :
    24*(2^k*(A.length+g)) + save (10*3^k) (2^k*A.length) ≤
    (4*k+25)*(2^k*A.length) := by
  have t := geometric k D (A:=A) (fun x => by have := h x;omega) size
  have u := Nat.mul_le_mul_left (2^k) (Nat.le_trans (Lime.demand h gap) (NovaCover.dominates A))
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos D)
  unfold Price at t
  rw [Nat.mul_comm (A.length+g),Nat.mul_left_comm (2^k) (2^D)] at u
  rw [Nat.mul_add,Nat.mul_left_comm (2^D) 24]
  omega

private theorem usePrice (T a k r f u s W : Nat) (p : 0 < T)
    (q : 3*(T*T)+T*f ≤ 3*W+T*(3*u+s))
    (e : Price T r k (a*f) (a*W)) :
    8*(a*(3*T+f))+save r (a*f) ≤ (4*k+25)*(a*f)+8*(a*(3*u+s)) := by
  have x := Nat.mul_le_mul_left a q
  unfold Price at e
  apply Nat.le_of_mul_le_mul_left _ p
  rw [←Nat.mul_left_comm T 3,←Nat.mul_add T,Nat.mul_left_comm a T,Nat.mul_add a (3*W),
    Nat.mul_left_comm a 3,Nat.mul_left_comm a T] at x
  rw [Nat.mul_add,Nat.mul_left_comm T 8,Nat.mul_add T ((4*k+25)*_),Nat.mul_left_comm T 8]
  omega

theorem axisBound {d : Nat} {A M : List (Box (d+1))} (h : Mixed A M)
    (i : Fin (d+1)) (k : Nat) (size : 2^k*total A (flag i) ≤ 10*3^k) :
    8*(2^k*(3*2^d+total A (flag i)))+save (10*3^k) (2^k*total A (flag i)) ≤
      (4*k+25)*(2^k*total A (flag i))+8*(2^k*(3*total M (flag i)+A.length)) := by
  have p : ∀ x, tally A x % 2 = 0 := fun x => by have := h x;omega
  have t := geometric k d (LimeFree.evenSingles p i) (by rw [LimeProfile.singles];exact size)
  rw [LimeProfile.singles] at t
  exact usePrice _ _ _ _ _ _ _ _ (Nat.two_pow_pos d) (NovaAxis.bound h i) t

theorem doubleAxis {d : Nat} {A : List (Box (d+1))} (h : Double A)
    (i : Fin (d+1)) (k : Nat) (size : 2^k*total A (flag i) ≤ 10*3^k) :
    8*(2^k*(3*2^d+total A (flag i)))+save (10*3^k) (2^k*total A (flag i)) ≤
      (4*k+25)*(2^k*total A (flag i))+8*(2^k*A.length) := by
  have m : Mixed A [] := fun x => by rw [h x];rfl
  simpa only [show total [] (flag i) = 0 by rfl, Nat.mul_zero, Nat.zero_add] using axisBound m i k size

theorem nine {A : List (Box 9)} (h : Double A) (bad : A.length < 512) (i : Fin 9) :
    60 ≤ total A (flag i) := by
  apply Nat.le_of_not_gt;intro lt
  have v := doubleAxis (d:=8) h i 5 (by omega)
  unfold save at v;omega

end Ternary.NovaSlope
