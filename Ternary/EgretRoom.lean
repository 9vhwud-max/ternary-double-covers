import Ternary.EgretRay

/-! A heavy child with a single available neighbour must pay for it. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem room {x y z : Fin 5} (d : y≠z) :
    Xij B x y+Xij B x z ≤ C B 2 := by
  have p := sum_two_le (Xij B x) d
  have u (k) : sumI (Xij B x)*(if k=x then 1 else 0)+Xij B x k ≤ sumI (Xij B k) := by
    by_cases e : k=x
    · subst k
      rw [ite_eq_left rfl,Nat.mul_one,show Xij B x x=0 by simp [Xij],Nat.add_zero]
      exact Nat.le_refl _
    rw [ite_eq_right e,Nat.mul_zero,Nat.zero_add,Xij_symm B x k]
    exact sumI_ge _ _
  have h := sumI_mono u
  rw [sumI_add,sumI_mul,sumI_delta,sum_Xij] at h
  omega

theorem force {x y : Fin 5} (h : Double B)
    (z : C B 0=0) (t : C B 1=7) (a : Xi B x=0) (b : Xi B y=0)
    (q : ∀ k, k≠y → Xij B x k=0) : 3≤Xij B x y := by
  classical
  by_cases p : shout B x y
  · exact shout_cost p b
  have e (k) : tax B x k=0 := by
    by_cases l : k=y
    · subst k; simp [tax,a,b,p]
    have := tax_pair h x k
    rw [q k l] at this
    omega
  have u : sumI (tax B x)=0 := by rw [funext e,sumI_zero]
  have := tax_row h a
  omega

theorem vanished (A : List (Box 6)) (ia : i≠a) (ik : i≠k) (ak : a≠k)
    (z : Xij A a k=0) (p : w≠v) (q : u≠v) (t : w≠u)
    (l : edge A i a k w=0) (h : edge A i a k u=0) :
    edge A i a k v=0 := by
  have g := edges A ia ik ak
  rw [perm3 _ p q t] at g
  have := edge_cap A ia ik ak v
  omega

end Ternary.Egret
