import Ternary.NovaSlope

namespace Ternary.NovaSlope
open Lower Chart HaloAxis HaloLiftAxis DawnMix KiteCore KiteFace
set_option maxHeartbeats 3800000

theorem minimum {d} (A : List (Box (d+1))) (i : Fin (d+1)) :
    ∃ v, 3*(hue A i v).length ≤ A.length ∧
      (singles A i).length+(hue A i v).length ≤ A.length ∧
      ∀ j, (restrictList A i j).length+(hue A i v).length ≤ A.length := by
  let p v := (hue A i v).length
  have k : ∃ j, p j ≤ p 0 ∧ p j ≤ p 1 ∧ p j ≤ p 2 := by
    by_cases u : p 0 ≤ p 1 ∧ p 0 ≤ p 2
    · exact ⟨0,by omega⟩
    by_cases w : p 1 ≤ p 2
    · exact ⟨1,by omega⟩
    exact ⟨2,by omega⟩
  obtain ⟨v,t⟩ := k
  unfold p at t
  have a := LimeCore.split A i
  simp only [LimeFree.hueSize,sum3] at a
  have b := KiteCore.classLength A i
  change sum3 (amount A i) = _ at b
  unfold sum3 at b
  rw [LimeProfile.singles]
  refine ⟨v,by omega,by omega,fun j => ?_⟩
  have e := LimeProfile.balance A i j
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> omega

def Credit (T t k x W : Nat) : Prop :=
  24*W+T*credit t x ≤ T*((4*(k+1)+25)*x)

theorem combine (T n t b x y z w k V B X Y Z W : Nat)
    (lo : t ≤ n) (hi : 2*n ≤ 3*t) (e : x+y+z+w=2*n)
    (u : 3*b ≤ n) (a : x+b ≤ n) (c : y+b ≤ n) (d : z+b ≤ n) (g : w+b ≤ n)
    (f : V=B+(X+Y+Z)) (l : B ≤ W+T*b)
    (p : Credit T t k x X) (q : Credit T t k y Y)
    (r : Credit T t k z Z) (s : Credit T t k w W) :
    Price (T*2) (3*t) (k+1) (2*n) (2*V) := by
  have h := Nat.mul_le_mul_left T (spread n t b x y z w lo hi e u a c d g)
  simp only [Nat.mul_add,Nat.mul_left_comm T 24] at h
  have E := congrArg (fun a => T*((4*(k+1)+25)*a)) e
  unfold Credit at *
  unfold Price
  generalize 4*(k+1)+25 = P at E p q r s ⊢
  simp only [Nat.mul_add,Nat.mul_left_comm P 2,Nat.mul_left_comm T 2] at E
  rw [Nat.mul_assoc T 2,Nat.mul_left_comm T 2,Nat.mul_assoc T 2,
    Nat.mul_left_comm T 2,Nat.mul_left_comm P 2,Nat.mul_left_comm T 2]
  omega

theorem scale (T k t c n b V B W w : Nat) (m X : Fin 3 → Nat)
    (lo : t ≤ c*n) (hi : 2*(c*n) ≤ 3*t) (e : w+sum3 m=2*n)
    (u : 3*b ≤ n) (a : w+b ≤ n) (r : ∀ j, m j+b ≤ n)
    (f : V=B+sum3 X) (l : B ≤ W+T*b)
    (p : Credit T t k (c*w) (c*W)) (q : ∀ j, Credit T t k (c*m j) (c*X j)) :
    Price (T*2) (3*t) (k+1) (2*(c*n)) (2*(c*V)) := by
  have E := congrArg (c * ·) e
  have U := Nat.mul_le_mul_left c u
  have F := congrArg (c * ·) f
  have L := Nat.mul_le_mul_left c l
  have G := Nat.mul_le_mul_left c a
  have R (j) := Nat.mul_le_mul_left c (r j)
  simp only [sum3,Nat.mul_add,Nat.mul_left_comm c 2,Nat.mul_left_comm c 3,
    Nat.mul_left_comm c T] at E U F L G R
  exact combine T (c*n) t (c*b) _ _ _ _ k _ _ _ _ _ _ lo hi
    (Eq.trans (Nat.add_comm _ _) E) U (R 0) (R 1) (R 2) G F L (q 0) (q 1) (q 2) p

end Ternary.NovaSlope
