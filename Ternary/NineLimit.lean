import Ternary.StepFloor
import Ternary.StepNine
import Ternary.Transform

/-!
# An integer obstruction at 489
An integer histogram is a feasible point for the entire family of
separable layer budgets in dimension nine, not a list of boxes.
At equal types every balanced triangle imposes a lower bound on the
necessary allowance per incidence; larger allowances only weaken a row.
-/
namespace Ternary.Chart.Step
open Relax

def witness (g : Nat → Nat) :=
  11*g 1 + 46*g 3 + 100*g 4 + 82*g 5 + 103*g 6 + 74*g 7 + 73*g 8

theorem witness_counts :
    witness (fun _ => 1) = 489 ∧ witness (fun k => 2^k) = 2*3^9 ∧
    witness (fun k => 9+k) = 7080 := by decide +kernel

private theorem mono {f g : Nat → Nat} (p : ∀ k, k ≤ 8 → f k ≤ g k) :
    witness f ≤ witness g := by
  have := p 1 (by decide)
  have := p 3 (by decide)
  have := p 4 (by decide)
  have := p 5 (by decide)
  have := p 6 (by decide)
  have := p 7 (by decide)
  have := p 8 (by decide)
  unfold witness
  omega

private def demand (F : Nat → Nat) := allWeight 9 (fun t => 50400*F t) 0

private theorem superpose (F G : Nat → Nat) (n t : Nat) :
    allWeight n (fun j => 50400*(F j+G j)) t =
    allWeight n (fun j => 50400*F j) t + allWeight n (fun j => 50400*G j) t := by
  simp only [weighted,Nat.mul_add,plus]

private theorem cost_add (F G : Nat → Nat) (k : Nat) :
    budget 9 (fun j => F j + G j) k = budget 9 F k + budget 9 G k := by
  unfold budget
  rw [← Nat.mul_add, ← cw_plus]
  exact congrArg _ (congrArg (fun f => costWeight (9-k) f 0) (by funext t; grind))

private theorem test_add {F G : Nat → Nat}
    (hF : demand F ≤ witness (budget 9 F)) (hG : demand G ≤ witness (budget 9 G)) :
    demand (fun i => F i+G i) ≤ witness (budget 9 (fun i => F i+G i)) := by
  unfold demand witness at *
  simp only [superpose,cost_add]
  omega

private def pulse (i j : Nat) := if j=i then 1 else 0

set_option maxHeartbeats 2000000 in
private theorem unit_test : ∀ i : Fin 10, demand (pulse i.val) ≤ witness (budget 9 (pulse i.val)) :=
  by decide +kernel

private theorem pulse_test (i : Fin 10) (a : Nat) :
    demand (fun j => if j=i.val then a else 0) ≤
    witness (budget 9 (fun j => if j=i.val then a else 0)) := by
  induction a with
  | zero =>
    have h : demand (fun _ => 0) = 0 := by
      unfold demand; simp [constant_aw]
    simp only [ite_self,h,Nat.zero_le]
  | succ a ih =>
    rw [show (fun j => if j=i.val then a.succ else 0) =
        (fun j => (if j=i.val then a else 0) + pulse i.val j) by
      funext j; unfold pulse; split <;> simp]
    exact test_add ih (unit_test i)

theorem witness_layers (F : Nat → Nat) :
    allWeight 9 (fun t => 50400*F t) 0 ≤ witness (budget 9 F) := by
  let G (n i : Nat) := if i < n then F i else 0
  have test (n : Nat) (hn : n ≤ 10) : demand (G n) ≤ witness (budget 9 (G n)) := by
    induction n with
    | zero =>
      have h : demand (G 0) = 0 := by simp [G,demand,constant_aw]
      rw [h]; omega
    | succ n ih =>
      rw [show G (n+1) = (fun j => G n j + if j=n then F n else 0) by
        funext j; unfold G; split <;> split <;> split <;> grind]
      exact test_add (ih (by omega)) (pulse_test ⟨n,hn⟩ (F n))
  have eq : allWeight 9 (fun t => 50400*F t) 0 = demand (G 10) := by
    unfold demand
    rw [weighted,weighted]
    apply agree
    intro k r e
    simp [G,show k < 10 by omega]
  rw [eq]
  apply Nat.le_trans (test 10 (by decide))
  apply mono
  intro k _
  unfold budget
  apply Nat.mul_le_mul_left
  apply cw_le
  intro t _ _
  have le (j : Nat) : G 10 j ≤ F j := by unfold G; split <;> omega
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (le t)) (Nat.mul_le_mul_right _ (le (t+1)))

def row (K : Nat → Nat → Nat) (k : Nat) := 2^k * costWeight (9-k) (K k) 0

theorem witness_all (F : Nat → Nat) (K : Nat → Nat → Nat)
    (h : ∀ k t, k ≤ 8 → t ≤ 9 → 25200*F t+F (t+1)*score k ≤ K k t) :
    allWeight 9 (fun t => 50400*F t) 0 ≤ witness (row K) := by
  apply Nat.le_trans (witness_layers F)
  apply mono
  intro k hk
  unfold row budget
  apply Nat.mul_le_mul_left
  apply cw_le
  intro j _ hj
  exact h _ _ hk (by omega)

/-- Includes arbitrary local shares per productive direction, even if
their numerical function differs on every layer. Only the equal-type
triangles are required of the candidate price table here. -/
theorem witness_endpoint (F : Nat → Nat) (S : Nat → Nat → Nat)
    (p : Nat → Nat → Nat → Nat)
    (cost : ∀ k t r, k ≤ 8 → t ≤ 9 → 1 ≤ r → r ≤ k → r*p k t r ≤ S k t)
    (paid : ∀ k t x y z, k ≤ 8 → t ≤ 9 → 1 ≤ x → 1 ≤ y → 1 ≤ z →
      x ≤ k → y ≤ k → z ≤ k → x+y+z ≤ 2*k+1 →
      50400*F (t+1) ≤ 2*(p k t x+p k t y+p k t z)) :
    allWeight 9 (fun t => 50400*F t) 0 ≤
      witness (row (fun k t => 25200*F t + S k t)) := by
  apply witness_all
  intro k t hk ht
  apply Nat.add_le_add_left
  exact endpoint_floor _ _ _ (p k t) hk (fun r => cost k t r hk ht)
    (fun x y z => paid k t x y z hk ht)

theorem witness_linear (s : Majorant 9) :
    allWeight 9 (fun t => 50400*s.F t) 0 ≤ witness (row (fun k t => 840*s.K k t)) :=
  witness_all _ _ fun k t hk ht => majorant_floor s t k ht (by omega) hk

/-- A row valid on the test histogram cannot be combined with volume
and the scalar eight-dimensional bound 262 to certify 490. -/
theorem ceiling {C : Nat → Nat} {T U c a b goal : Nat}
    (valid : T ≤ witness C)
    (box : ∀ k, k ≤ 9 → C k+c*(9+k)+a*2^k ≤ U+b*2^k)
    (strict : (goal-1)*U+b*(2*3^9) < T+c*(27*262)+a*(2*3^9)) : goal ≤ 489 := by
  have hb := mono (f := fun k => C k+c*(9+k)+a*2^k) (g := fun k => U+b*2^k)
    (fun k hk => box k (by omega))
  unfold witness at hb valid
  simp only [Nat.reducePow,Nat.reduceAdd] at hb
  apply Nat.le_of_not_gt
  intro hg
  have := Nat.mul_le_mul_right U (show 489 ≤ goal-1 by omega)
  omega

end Ternary.Chart.Step
