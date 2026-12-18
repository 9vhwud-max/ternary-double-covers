import Ternary.Layers

/-!
# Lifting costs by slicing

Every fixed coordinate and letter give a double cover one dimension
down. When all such restrictions are summed, a singleton side contributes
once without changing the pair count. A pair side contributes twice,
with one pair removed.
-/

namespace Ternary.Chart
open Lower

variable {d : Nat} {α : Type}

private def shrink : {n : Nat} → Word α (n+1) → Fin (n+1) → Word α n
  | 0, x, _ => x.2
  | n+1, x, i => Fin.cases (motive := fun _ => Word α (n+1)) x.2
      (fun j => (x.1, shrink x.2 j)) i

private def extendAt : {n : Nat} → Word α n → Fin (n+1) → α → Word α (n+1)
  | 0, x, _, v => (v,x)
  | n+1, x, i, v => Fin.cases (motive := fun _ => Word α (n+2)) (v,x)
      (fun j => (x.1, extendAt x.2 j v)) i

private theorem hit_extend (x : Box (d+1)) (p : Point d) (i : Fin (d+1)) (v : Fin 3) :
    hit x (extendAt p i v) = (axis x i).hit v * hit (shrink x i) p := by
  induction d with
  | zero => rw [show i = 0 by omega]; rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change x.1.hit p.1 * hit x.2 (extendAt p.2 j v) =
        (axis x.2 j).hit v * (x.1.hit p.1 * hit (shrink x.2 j) p.2)
      rw [ih, Nat.mul_left_comm]

private theorem pairs_head (x : Box (d+1)) :
    pairs x = pairs x.2 + isPair x.1 := by
  rw [pairs]
  cases x.1 <;> rfl

private theorem pairs_shrink (x : Box (d+1)) (i : Fin (d+1)) :
    pairs x = pairs (shrink x i) + isPair (axis x i) := by
  induction d with
  | zero =>
    rw [show i = 0 by omega]
    exact pairs_head x
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact pairs_head x
    | succ j =>
      change pairs x = pairs (d := n+1) (x.1, shrink x.2 j) + isPair (axis x.2 j)
      rw [pairs_head x, pairs_head (d := n) (x.1, shrink x.2 j), ih x.2 j]
      exact Nat.add_right_comm _ _ _

private def restrictList (L : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :
    List (Box d) :=
  (L.filter fun x => decide ((axis x i).hit v = 1)).map (fun x => shrink x i)

private theorem restrict_total (L : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3)
    (f : Box d → Nat) :
    total (restrictList L i v) f = total L (fun x => (axis x i).hit v * f (shrink x i)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have h : (axis x i).hit v = 0 ∨ (axis x i).hit v = 1 := by
      cases axis x i <;> simp only [Side.hit] <;> split <;> omega
    unfold restrictList at ih ⊢
    rcases h with h|h <;> simp [h, ih]

private theorem restrict_double {L : List (Box (d+1))} (h : Double L)
    (i : Fin (d+1)) (v : Fin 3) : Double (restrictList L i v) := by
  intro p
  change total (restrictList L i v) (fun b => hit b p) = 2
  rw [restrict_total]
  simp only [← hit_extend]
  exact h (extendAt p i v)

private theorem sumI_constant (n a : Nat) : sumI (fun _ : Fin n => a) = n * a := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => simp only [sumI, ih, Nat.succ_mul, Nat.add_comm]

private theorem sumI_singles (x : Box d) :
    sumI (fun i => 1 - isPair (axis x i)) = d - pairs x := by
  have h : (fun i => 1 - isPair (axis x i) + isPair (axis x i)) =
      (fun _ : Fin d => 1) := by
    funext i
    cases axis x i <;> rfl
  have he := congrArg sumI h
  rw [sumI_add, sumI_pairs, sumI_constant, Nat.mul_one] at he
  omega

private theorem side_mass (s : Side) : s.hit 0 + s.hit 1 + s.hit 2 = 1 + isPair s := by
  cases s with
  | one a | omitOne a => revert a; decide

private theorem box_lift (g : Nat → Nat) (x : Box (d+1)) :
    sumI (fun i => (1 + isPair (axis x i)) * g (pairs (shrink x i))) =
      (d+1-pairs x)*g (pairs x) + 2*pairs x*g (pairs x-1) := by
  have he : (fun i => (1 + isPair (axis x i)) * g (pairs (shrink x i))) =
      fun i => g (pairs x) * (1 - isPair (axis x i)) +
        (2 * g (pairs x-1)) * isPair (axis x i) := by
    funext i
    rw [pairs_shrink x i]
    cases axis x i <;> simp [isPair]
  rw [he, sumI_add, sumI_mul, sumI_mul, sumI_singles, sumI_pairs]
  ac_rfl

/-- Lift any lower bound on a pair-count cost by summing all coordinate slices. -/
theorem lift_cost {d : Nat} (g : Nat → Nat) (b : Nat)
    (hcost : ∀ L : List (Box d), Double L → b ≤ total L (fun x => g (pairs x)))
    (L : List (Box (d+1))) (h : Double L) :
    3*(d+1)*b ≤ total L (fun x => (d+1-pairs x)*g (pairs x) +
      2*pairs x*g (pairs x-1)) := by
  have bound (i : Fin (d+1)) : 3*b ≤
      total L (fun x => (1 + isPair (axis x i)) * g (pairs (shrink x i))) := by
    have hs (v : Fin 3) := hcost _ (restrict_double h i v)
    have ht := Nat.add_le_add (Nat.add_le_add (hs 0) (hs 1)) (hs 2)
    simp only [restrict_total, ← total_plus, ← Nat.add_mul, side_mass] at ht
    exact Nat.le_trans (by omega) ht
  have he := sumI_mono bound
  rw [sumI_constant, sumI_swap] at he
  simp only [box_lift] at he
  rwa [show 3*(d+1)*b = (d+1)*(3*b) by ac_rfl]

end Ternary.Chart
