import Ternary.MeadowlarkLayer

/-! Letter sections and a nonpoint rank budget. -/
namespace Ternary.Meadowlark
open Lower Chart
set_option maxHeartbeats 3590000
set_option maxRecDepth 4096

open Chart.Step
variable {d : Nat} {L : List (Box d)}
theorem uniform_sum (n a : Nat) : sumI (fun _ : Fin n => a) = n * a := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => simp only [sumI, ih, Nat.succ_mul, Nat.add_comm]

theorem slice_price {b : Nat} (prev : ∀ A : List (Box d), StarLit A → b ≤ A.length)
    {L : List (Box (d+1))} (h : StarLit L) :
    3*(d+1)*b ≤ total L (fun x => d+1+pairs x) := by
  have bound (i : Fin (d+1)) : 3*b ≤ total L (fun x => 1 + isPair (axis x i)) := by
    have hs (v : Fin 3) : b ≤ total (restrictList L i v) (fun _ => 1) := by
      rw [total_const,Nat.one_mul]; exact prev _ (letters h i v)
    have ht := Nat.add_le_add (Nat.add_le_add (hs 0) (hs 1)) (hs 2)
    simp only [restrict_total,Nat.mul_one,← total_plus,side_mass] at ht
    exact Nat.le_trans (by omega) ht
  have he := sumI_mono bound
  rw [uniform_sum,sumI_swap] at he
  simp only [sumI_add,uniform_sum,Nat.mul_one,sumI_pairs] at he
  rwa [show 3*(d+1)*b = (d+1)*(3*b) by ac_rfl]

theorem step_bound {d b target : Nat}
    (prev : ∀ L : List (Box d), StarLit L → b ≤ L.length)
    (f : List Nat) (c cap : Nat)
    (f0 : coeff f 0=0)
    (hcost : ∀ k : Fin (d+2),
      Goosander.budget (d+1) (coeff f) k.val + c*(d+1+k.val) ≤ cap)
    (hstrict : (target-1)*cap <
      allWeight (d+1) (fun t => 50400*coeff f t) 0 + c*(3*(d+1)*b))
    {L : List (Box (d+1))} (h : StarLit L) : target ≤ L.length := by
  have hs := slice_price prev h
  have hc := total_le L
      (fun x => Goosander.budget (d+1) (coeff f) (pairs x) + c*(d+1+pairs x))
      (fun _ => cap) (fun x _ => hcost ⟨pairs x, Nat.lt_succ_of_le (pairs_le x)⟩)
  rw [total_plus,total_scale,total_const] at hc
  have hb := Nat.lt_of_lt_of_le hstrict
    (Nat.le_trans (Nat.add_le_add (layer (coeff f) f0 h) (Nat.mul_le_mul_left c hs)) hc)
  apply Nat.le_of_not_lt
  intro hn
  apply Nat.not_le_of_lt hb
  rw [Nat.mul_comm cap]
  exact Nat.mul_le_mul_right _ (by omega)

end Ternary.Meadowlark
