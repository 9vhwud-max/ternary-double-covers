import Ternary.WarblerCauchy

/-! The clipped contact count and a second reciprocal inequality. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

def clip (m : Nat) (x : Nat → Nat) (i : Nat) := min m (2*x i)

theorem clip_pays {m T : Nat} {H w x : Nat → Nat} {i j : Nat}
    (p : T ≤ H i * w i) (q : T ≤ H j * w j) :
    (2*T*clip m x i)*clip m x j ≤
      (2*m*H i)*(w j*x j) + (2*m*(w i*x i))*H j := by
  have e := Nat.mul_le_mul_right (clip m x i * clip m x j) (cross_price p q)
  have a := Nat.mul_le_mul_right (H i*w j)
    (Nat.mul_le_mul (Nat.min_le_left m (2*x i)) (Nat.min_le_right m (2*x j)))
  have b := Nat.mul_le_mul_right (H j*w i)
    (Nat.mul_le_mul (Nat.min_le_right m (2*x i)) (Nat.min_le_left m (2*x j)))
  unfold clip at e ⊢
  grind

theorem clip_total (m : Nat) (x : Nat → Nat) {A : List Nat} {H w : Nat → Nat} {T : Nat}
    (v : ∀ i ∈ A, T ≤ H i * w i) :
    let S := total A (clip m x)
    T*S*S ≤ 2*m*total A H*dot A w x := by
  have g (i : Nat) (hi : i ∈ A) :=
    total_le A _ _ (fun j hj => clip_pays (x:=x) (m:=m) (v i hi) (v j hj))
  have h := total_le A _ _ g
  simp only [total_plus,total_scale,sum_rhs] at h
  dsimp only [dot]
  grind

theorem clip_split (A : List Nat) (m : Nat) (x : Nat → Nat) :
    total A (clip m x) + total A (loss m x) = A.length*m := by
  induction A with
  | nil => simp
  | cons i A ih =>
    rw [total_cons,total_cons,List.length_cons,Nat.succ_mul]
    have z : clip m x i + loss m x i = m := by unfold clip loss; omega
    omega

theorem loss_total {A : List Nat} {m : Nat} {x : Nat → Nat}
    (h : 5 * sqLoss A m x < 7*(m*m)) :
    let Y := total A (loss m x)
    5*(Y*Y) ≤ 7*A.length*(m*m) := by
  have k := cauchy A (fun _ => 1) (loss m x)
  simp only [energy,dot,Nat.one_mul,total_const] at k
  have u := Nat.mul_le_mul_left A.length (Nat.le_of_lt h)
  unfold sqLoss energy at u
  dsimp only
  grind

end Ternary.Warbler
