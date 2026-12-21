import Ternary.AuroraDenseTrace

/-! Completion bounds from the visible singleton slice, with all three
colours retained. They apply before choosing an invisible box. -/
namespace Ternary.AuroraDense
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Chart Lower SupportCode Surge
open scoped Classical
variable {n d : Nat}

variable {L : List (Box (n+1))} {i : Fin (n+1)}

def floorCost (L : List (Box (n+1))) (i : Fin (n+1)) (a : Fin 3) :=
  (census 1 1 (prescribed L i a) + (2^n - 1)) / 2^n

theorem bin_bound (h : Double L) (i : Fin (n+1)) (a : Fin 3) :
    floorCost L i a ≤ (bin L i (.omitOne a)).length := by
  have b : census 1 1 (prescribed L i a) ≤ census 1 1 (count (bin L i (.omitOne a))) := by
    apply census_mono;intro y
    rw [←invisible h];exact Nat.mod_le _ _
  rw [census_count] at b
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr
  rw [Nat.mul_comm _ (2^n),Nat.mul_succ]
  have := Nat.two_pow_pos n;omega

theorem bin_sum (L : List (Box (n+1))) (i : Fin (n+1)) :
    singles L i + sum3 (fun a => (bin L i (.omitOne a)).length) = L.length := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [single_eq] at ih ⊢
    unfold bin at ih ⊢
    cases h : axis b i with
    | one v => simp [sum3,h,flag,isPair,total_cons] at ih ⊢ <;> omega
    | omitOne v =>
      rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
        simp [sum3,h,flag,isPair,total_cons] at ih ⊢ <;> omega

theorem visible_bound (h : Double L) (i : Fin (n+1)) :
    singles L i + sum3 (floorCost L i) ≤ L.length := by
  have := bin_bound h i 0;have := bin_bound h i 1;have := bin_bound h i 2
  have t := bin_sum L i;simp only [sum3] at t ⊢;omega

theorem visible_test (h : Double L)
    (s : 2^(n+1) ≤ singles L i + sum3 (floorCost L i)) : 2^(n+1) ≤ L.length :=
  Nat.le_trans s (visible_bound h i)

theorem sibling_count (L : List (Box (n+1))) (i : Fin (n+1)) (a : Fin 3) :
    (restrictList L i a).length + singles L i + (bin L i (.omitOne a)).length =
      L.length + (bin L i (.one a)).length := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [single_eq] at ih ⊢
    unfold bin restrictList at ih ⊢
    cases h : axis b i with
    | one v | omitOne v =>
      by_cases e : v=a <;>
        simp [flag,isPair,h,total_cons,Side.hit,e,Ne.symm] at ih ⊢ <;> omega

theorem exclusion (h : Double L) (i : Fin (n+1)) (a : Fin 3) (b : Nat)
    (prev : b ≤ (restrictList L i a).length) :
    b + singles L i + floorCost L i a ≤ L.length + (bin L i (.one a)).length := by
  have := sibling_count L i a;have := bin_bound h i a;omega

theorem visible_five (h : Double L) (w : Five L) (i : Fin (n+1)) (a : Fin 3) :
    214*2^n/235+1 + singles L i + floorCost L i a ≤
      L.length + (bin L i (.one a)).length := by
  apply exclusion h
  apply Nat.succ_le_of_lt
  rw [Nat.div_lt_iff_lt_mul (by decide : 0<235),Nat.mul_comm _ 235]
  exact SurgeT.Pair.ratio (restrict_double h i a) (inherit_five w i a)

theorem visible_one (h : Double L) (w : Five L) (e : Hits L i) (a : Fin 3) :
    2^n+1 + singles L i + floorCost L i a ≤
      L.length + (bin L i (.one a)).length := by
  apply exclusion h
  apply strict_four (restrict_double h i a)
  intro j
  have b := w (skip i j)
  have t := inherit_size L i a j
  have := e (skip i j)
  omega

theorem visible_block_test (h : Double L) (w : Five L) (e : Hits L i) (a : Fin 3)
    (s : 2^n + (bin L i (.one a)).length ≤ singles L i + floorCost L i a) :
    2^(n+1) < L.length := by
  have := visible_one h w e a
  rw [Nat.pow_succ];omega

end Ternary.AuroraDense
