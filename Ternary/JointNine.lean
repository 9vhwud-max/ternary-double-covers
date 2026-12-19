import Ternary.EightJoint

/-!
# The three sections must pay together

An eight-dimensional price need not be sharp simultaneously at the
three letters. We use both the common rank-one budget of the parent
and the fact that a given occurrence is absent at some letter.
-/
namespace Ternary.Joint
open Lower Chart

variable {d : Nat}

theorem rank_one (L : List (Box (d+1))) (i : Fin (d+1)) :
    C L 1 ≤ Xi L i + sum3 (fun v => C (restrictList L i v) 1) := by
  unfold C Xi sum3
  simp only [restrict_total, ← total_plus, ← Nat.add_mul, side_mass]
  apply total_le
  intro x _
  rw [pairs_shrink x i]
  cases axis x i <;> simp [isPair]
  exact Nat.le_add_left _ _

theorem per_axis (L : List (Box (d+1))) (i : Fin (d+1)) (k : Nat) :
    sum3 (fun v => C (restrictList L i v) k) =
      total L (fun x => (1+isPair (axis x i)) * (if pairs (shrink x i)=k then 1 else 0)) := by
  simp only [C,sum3,restrict_total, ← total_plus, ← Nat.add_mul, side_mass]

theorem all_axes (L : List (Box (d+1))) (k : Nat) :
    sumI (fun i => sum3 (fun v => C (restrictList L i v) k)) =
      (d+1-k)*C L k + 2*(k+1)*C L (k+1) := by
  simp only [per_axis,sumI_swap]
  simp only [C,← total_scale,← total_plus]
  apply congrArg (total L)
  funext x
  have he : (fun i => (1+isPair (axis x i)) * (if pairs (shrink x i)=k then 1 else 0)) =
      fun i => (1-isPair (axis x i)) * (if pairs x=k then 1 else 0) +
        2*isPair (axis x i) * (if pairs x=k+1 then 1 else 0) := by
    funext i
    rw [pairs_shrink x i]
    cases axis x i <;> simp [isPair] <;> rfl
  have sing : sumI (fun i => 1-isPair (axis x i)) = d+1-pairs x := by
    have hc (n : Nat) : sumI (fun _ : Fin n => 1) = n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [sumI,ih,Nat.add_comm]
    have hs : (fun i => (1-isPair (axis x i))+isPair (axis x i)) = fun _ => 1 := by
      funext i; cases axis x i <;> rfl
    have := congrArg sumI hs
    rw [sumI_add,sumI_pairs,hc] at this
    omega
  rw [he,sumI_add]
  by_cases e : pairs x=k
  · simp only [e,ite_true,Nat.mul_one,show k ≠ k+1 by omega, ite_false,
      Nat.mul_zero,sumI_zero,Nat.add_zero]
    rw [sing,e]
  by_cases f : pairs x=k+1
  · simp [f,sumI_zero,sumI_mul,sumI_pairs]
  · simp [e,f,sumI_zero]

def charge (a b c : Nat) := 19*a+14*b+4*c

def row (a b c : Nat) : Prop :=
  102 ≤ charge a b c ∧ 94+4*a ≤ charge a b c ∧
  ((a=0 ∧ (b ≤ 7 ∨ 110 ≤ charge a b c)) ∨
   (2 ≤ a ∧ a%2=0 ∧ (b=0 ∨ 110 ≤ charge a b c) ∧ 102+2*b ≤ charge a b c ∧ 92+4*a+2*b ≤ charge a b c))

theorem eight_row {L : List (Box 8)} (h : Double L) :
    row (C L 0) (C L 1) (C L 2) := by
  have hc := eight_cut h
  have h₁ := eight_next h
  obtain ⟨m,hm⟩ := volume_low h
  unfold row charge
  by_cases hz : C L 0 = 0
  · omega
  have a : C L 0 = 2 ∨ C L 0 = 4 ∨ 6 ≤ C L 0 := by omega
  rcases a with a|a|a
  · have : C L 1=0 ∨ C L 1=2 ∨ C L 1=4 ∨ 6 ≤ C L 1 := by omega
    rcases this with t|t|t|t <;> omega
  · have : C L 1=1 ∨ 3 ≤ C L 1 := by omega
    rcases this with t|t <;> omega
  · omega

theorem triple {a b c p q r s t w u : Nat}
    (x : row a b c) (y : row p q r) (z : row s t w)
    (tot : a+p+s=2*u) (pa : a≤u) (pp : p≤u) (ps : s≤u)
    (hb : 11 ≤ u + (b+q+t)) :
    306+4*u ≤ charge a b c + charge p q r + charge s t w := by
  rcases x with ⟨x₁,x₂,hx|hx⟩ <;>
    rcases y with ⟨y₁,y₂,hy|hy⟩ <;>
    rcases z with ⟨z₁,z₂,hz|hz⟩ <;> omega

theorem section_gain {L : List (Box 9)} (h : Double L)
    (ha : C L 0=0) (hb : 11 ≤ C L 1) (i : Fin 9) :
    306+4*Xi L i ≤ 19*sum3 (fun v => C (restrictList L i v) 0) +
      14*sum3 (fun v => C (restrictList L i v) 1) +
      4*sum3 (fun v => C (restrictList L i v) 2) := by
  have rowv (v : Fin 3) := eight_row (restrict_double h i v)
  have hs := together L i (zero 8)
  have hc (v : Fin 3) := cap L i (zero 8) v
  simp only [zero_eq,freq_one,freq_zero,ha,Nat.zero_add,sum3] at hs hc
  have hr := Nat.le_trans hb (rank_one L i)
  rw [sum3] at hr
  have he := triple (rowv 0) (rowv 1) (rowv 2) hs.symm (hc 0) (hc 1) (hc 2) hr
  unfold charge at he
  simp only [sum3]
  omega

/-- The coefficient of rank one drops by four relative to the
unconditional lift of the eight-dimensional congruence cut. -/
theorem joint_nine {L : List (Box 9)} (h : Double L)
    (ha : C L 0=0) (hb : 11 ≤ C L 1) :
    2754 ≤ 146*C L 1 + 84*C L 2 + 24*C L 3 := by
  have hi := sumI_mono (section_gain h ha hb)
  simp only [sumI_add,sumI_mul,all_axes,sum_Xi,ha,Nat.reduceAdd] at hi
  rw [show sumI (fun _ : Fin 9 => 306) = 2754 by decide +kernel] at hi
  omega

theorem at_least_48 {L : List (Box 9)} (h : Double L)
    (ha : C L 0=0) (hb : C L 1=11) (hc : C L 2=0) : 48 ≤ C L 3 := by
  have := joint_nine h ha (by omega)
  omega

/-- The integer profile used to prove the price ceiling is not realizable.
Only the first four coordinates of the profile are needed. -/
theorem not_previous_witness {L : List (Box 9)} (h : Double L) :
    ¬ (C L 0=0 ∧ C L 1=11 ∧ C L 2=0 ∧ C L 3=46) := by
  rintro ⟨a,b,c,e⟩
  have := at_least_48 h a b c
  omega

end Ternary.Joint
