import Ternary.CascadeDefs
import Ternary.TripodTrace

/-! Binomial census transforms over the five distinguished coordinates.
No axis permutation, independence assumption, or division is needed. -/
namespace Ternary.Active.Refine.Cascade
open Chart Lower SupportCode
variable {d : Nat}
open scoped Classical

def expand (a : Nat) : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | n+1, f => a * expand a n f + expand a n (fun j => f (1+j))

private theorem head (A : Fin (d+1) → Prop) (u : Cut) (x : Window d) :
    h A (u,x) = (if ¬A 0 ∧ u = none then 1 else 0) + h (fun i : Fin d => A i.succ) x := by
  rfl

private theorem sizes (A : Fin (d+1) → Prop) :
    size A = (if ¬A 0 then 1 else 0) + size (fun i : Fin d => A i.succ) := by
  rfl

private theorem sides (A : Fin (d+1) → Prop) (b : Box (d+1)) :
    k A b = (if ¬A 0 then 1-isPair b.1 else 0) + k (fun i : Fin d => A i.succ) b.2 := by
  rfl

theorem all_words (A : Fin d → Prop) (w : Nat → Nat) :
    4^(size A) * census 1 1 (fun x => w (h A x)) = 4^d * expand 3 (size A) w := by
  classical
  induction d generalizing w with
  | zero => simp [h,size,sumI,census,expand]
  | succ d ih =>
    let B := fun i : Fin d => A i.succ
    have a := ih B w
    have r := ih B (fun j => w (1+j))
    rw [sizes,census]
    by_cases e : A 0
    · simp only [e, not_true, false_and, ite_false, head, Nat.zero_add, Nat.one_mul,
        census_add, Nat.pow_succ]
      unfold B at a
      grind
    · simp only [e, not_false_eq_true, true_and, ite_true, head, reduceCtorEq, ite_false,
        Nat.zero_add, Nat.one_mul, census_add, Nat.one_add, Nat.pow_succ, expand]
      simp only [Nat.one_add] at r
      unfold B at a r
      grind

private theorem factor_hit (b : Box (d+1)) (u : Cut) (x : Window d) :
    oddHit (d:=d+1) (u,x) b = (overlap u b.1%2) * oddHit x b.2 := by
  change overlap u b.1 * vol x b.2 % 2 = _
  rw [Nat.mul_mod]
  unfold oddHit
  have z : overlap u b.1%2=0 ∨ overlap u b.1%2=1 := by omega
  rcases z with e|e <;> simp [e]

private theorem digits (s : Side) :
    overlap none s%2 = 1-isPair s ∧ sum3 (fun v => overlap (some v) s%2) = 1+isPair s ∧
    (isPair s = 0 ∨ isPair s = 1) := by
  cases s <;> rename_i a <;> revert a <;> decide

private theorem steps (A : Fin (d+1) → Prop) (b : Box (d+1)) (w : Nat → Nat) :
    census 1 1 (fun x => oddHit x b * w (h A x)) =
      (1-isPair b.1)*census 1 1 (fun x => oddHit x b.2 *
        w ((if ¬A 0 then 1 else 0) + h (fun i : Fin d => A i.succ) x)) +
      (1+isPair b.1)*census 1 1 (fun x => oddHit x b.2 * w (h (fun i : Fin d => A i.succ) x)) := by
  classical
  rw [census, ←census_mul, ←census_mul, ←census_add]
  apply congrArg (census 1 1)
  funext x
  have s := digits b.1
  simp only [sum3] at s
  rw [←s.1, ←s.2.1]
  simp only [head, factor_hit, and_true, reduceCtorEq, and_false, ite_false, Nat.zero_add,
    Nat.one_mul, Nat.add_mul, Nat.mul_assoc]

theorem on_box (A : Fin d → Prop) (b : Box d) (w : Nat → Nat) :
    2^(k A b) * census 1 1 (fun x => oddHit x b * w (h A x)) =
      2^d * expand 1 (k A b) w := by
  classical
  induction d generalizing w with
  | zero => simp [h,k,sumI,census,expand,oddHit,vol]
  | succ d ih =>
    have a := ih (fun i : Fin d => A i.succ) b.2 w
    have r := ih (fun i : Fin d => A i.succ) b.2 (fun j => w (1+j))
    rw [steps,sides]
    rcases (digits b.1).2.2 with e|e <;> by_cases z : A 0 <;>
      simp only [e,z,not_true,not_false_eq_true,ite_false,ite_true,Nat.sub_zero,Nat.sub_self,
        Nat.zero_add,Nat.zero_mul,Nat.add_zero,Nat.one_mul,Nat.one_add,Nat.pow_succ,expand] at * <;>
      grind

theorem layers {A : Fin d → Prop} {L : List (Box d)} {x : Window d} {b : Box d}
    (mem : b ∈ L) (hit : oddHit x b = 1) : h A x ≤ k A b := by
  classical
  apply sumI_mono
  intro i
  split
  · rename_i e
    have m := Foot.carried (i:=i) (x:=x) (u:=axis x i) mem (by rw [put_back]; exact hit)
    have q := Foot.in_line (i:=i) (x:=x) (b:=b) (List.mem_filter.mp m).2 (axis x i)
    rw [put_back,hit,e.2] at q
    simp only [e.1]
    have z : ∀ s : Side, 1 = Foot.edge s none → 1 ≤ 1-isPair s := by
      intro s; cases s <;> rename_i a <;> revert a <;> decide
    exact z _ q
  · omega

end Ternary.Active.Refine.Cascade
