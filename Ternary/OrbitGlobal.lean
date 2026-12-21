import Ternary.OrbitNeed

/-! A quadratic bound across all requests assigned to the same actual box. -/
namespace Ternary.Active.Refine.Foot.Offset.Free.Orbit
open Lower Chart SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b : Box d}
  {B : List (Box d)} {A : Box d → Fin d → Window d → Nat}

def Good (A : Box d → Fin d → Window d → Nat) (H : Nat) (b : Box d) (z : Nat) :=
  ∀ j, j ≤ span A b → coeff d H (span A b) * j ≤ z + 6*(j*j)

theorem budget (cov : Double L) (r : Legal L B A) {H z : Nat} (ok : Good A H b z) :
    2*census 1 1 (fun x => sumI (fun i => ticket L A H b i x)) ≤ 2^d*z := by
  have f (x : Window d) : coeff d H (span A b) * shadow A b x ≤
      z * oddHit x b + 6*(shadow A b x * paths A b x) := by
    have t := ok _ (edges r b x)
    have u : oddHit x b = 0 ∨ oddHit x b = 1 := by unfold oddHit; omega
    rcases u with t'|t' <;> simp [shadow,t'] <;> exact t
  have h := census_mono 1 1 f
  rw [census_mul,census_add,census_mul,census_mul,odd_count,Nat.mul_comm z] at h
  have := quadratic cov r b H
  omega

theorem global_cost (cov : Double L) (r : Routed L B A) {H : Nat} {g : Box d → Nat}
    (ok : ∀ b ∈ B, Good A H b (g b)) :
    H*H*(6*2^d + total L rate) ≤ H*H*(6*L.length) + total B g := by
  have a := total_le B _ (fun b => 2^d*g b) (fun b m => budget cov r.toLegal (ok b m))
  rw [total_scale B g,total_scale] at a
  have u := demand cov r H
  have m := Nat.mul_le_mul_left (H*H) (deficit cov)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (H*H) 2] at m
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_add (2^d),Nat.mul_left_comm (2^d) (H*H),Nat.mul_left_comm (2^d) (H*H),
    Nat.mul_add,Nat.mul_left_comm (2^d) 6,Nat.mul_left_comm (2^d) 6,
    ←Nat.mul_pow,show 2*2=4 by decide]
  rw [Nat.mul_add (H*H)]; omega

theorem necessary (cov : Double L) (r : Routed L B A) {H : Nat} {g : Box d → Nat}
    (ok : ∀ b ∈ B, Good A H b (g b)) (v : L.length < 2^d) :
    H*H*(6*(2^d-L.length) + 18) ≤ total B g := by
  have e := global_cost cov r ok
  have f := minimum cov (Dual.dimension cov v)
  have u := Nat.mul_le_mul_left (H*H) (show
    6*(2^d-L.length) + 18 + 6*L.length ≤ 6*2^d + total L rate by omega)
  rw [Nat.mul_add] at u
  omega

theorem clearing (cov : Double L) (r : Routed L B A) {H : Nat} {g : Box d → Nat}
    (ok : ∀ b ∈ B, Good A H b (g b)) (low : total B g < H*H*24)
    {C : List (Dual.Pair d)} (idx : Index L C) :
    2 * total C (Free.volume L) ≤ credit L C ∧ 2^d ≤ L.length := by
  have a : 2^d ≤ L.length := by
    apply Nat.le_of_not_lt; intro v
    have q := necessary cov r ok v
    have := Nat.mul_le_mul_left (H*H) (show 24 ≤ 6*(2^d-L.length)+18 by omega)
    omega
  have e := Nat.mul_le_mul_left (2^d) a
  rw [←Nat.mul_pow,show 2*2=4 by decide] at e
  have := conservation cov idx
  exact ⟨by omega,a⟩

end Ternary.Active.Refine.Foot.Offset.Free.Orbit
