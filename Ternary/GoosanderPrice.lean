import Ternary.GoosanderLayer

/-! Exact nonnegative prices with the floor on each of the three letter cuts. -/
namespace Ternary.Goosander
open Lower Chart
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

open Chart.Step
variable {d : Nat} {L : List (Box d)}
open Browncreeper
private theorem sumI_constant (n a : Nat) : sumI (fun _ : Fin n => a) = n * a := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => simp only [sumI, ih, Nat.succ_mul, Nat.add_comm]

theorem slice_price {b : Nat} (prev : ∀ A : List (Box d), Lit A → b ≤ A.length)
    {L : List (Box (d+1))} (h : Lit L) :
    3*(d+1)*b ≤ total L (fun x => d+1+pairs x) := by
  have bound (i : Fin (d+1)) : 3*b ≤ total L (fun x => 1 + isPair (axis x i)) := by
    have hs (v : Fin 3) : b ≤ total (restrictList L i v) (fun _ => 1) := by
      rw [total_const,Nat.one_mul]; exact prev _ (Browncreeper.fixed h i v)
    have ht := Nat.add_le_add (Nat.add_le_add (hs 0) (hs 1)) (hs 2)
    simp only [restrict_total,Nat.mul_one,← total_plus,side_mass] at ht
    exact Nat.le_trans (by omega) ht
  have he := sumI_mono bound
  rw [sumI_constant,sumI_swap] at he
  simp only [sumI_add,sumI_constant,Nat.mul_one,sumI_pairs] at he
  rwa [show 3*(d+1)*b = (d+1)*(3*b) by ac_rfl]

def budget (d : Nat) (F : Nat → Nat) (k : Nat) :=
  2^k * costWeight (d-k) (fun t => 25200*F t + F (t+1)*Step.score k) 0

theorem step_bound {d b target : Nat}
    (prev : ∀ L : List (Box d), Lit L → b ≤ L.length)
    (f : List Nat) (c cap : Nat)
    (hcost : ∀ k : Fin (d+2),
      budget (d+1) (coeff f) k.val + c*(d+1+k.val) ≤ cap)
    (hstrict : (target-1)*cap <
      allWeight (d+1) (fun t => 50400*coeff f t) 0 + c*(3*(d+1)*b))
    {L : List (Box (d+1))} (h : Lit L) : target ≤ L.length := by
  have hs := slice_price prev h
  have hc := total_le L
      (fun x => budget (d+1) (coeff f) (pairs x) + c*(d+1+pairs x))
      (fun _ => cap) (fun x _ => hcost ⟨pairs x, Nat.lt_succ_of_le (pairs_le x)⟩)
  rw [total_plus,total_scale,total_const] at hc
  have hb := Nat.lt_of_lt_of_le hstrict
    (Nat.le_trans (Nat.add_le_add (layer (coeff f) h) (Nat.mul_le_mul_left c hs)) hc)
  apply Nat.le_of_not_lt
  intro hn
  apply Nat.not_le_of_lt hb
  rw [Nat.mul_comm cap]
  exact Nat.mul_le_mul_right _ (by omega)

end Ternary.Goosander
