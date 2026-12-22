import Ternary.EmberPatternPrice

/-! Nine-instance scale for variable activity, without any inductive
hypothesis in the remaining dimension. -/
namespace Ternary.EmberPattern
open Lower Chart DawnMix
set_option maxHeartbeats 1500000
variable {d : Nat} {A S M : List (Box (d+3))}

/-- Non-uniform activity; inactive tails are included. -/
theorem variablePrice (h : Mixed (A++S) M) (p : Pairs A) :
    18*2^d ≤ 2*(A.length + DawnMix.cost S + DawnMix.cost M) + debt S := by
  have a := globalFee h p
  have b := allowance S M
  rw [show 4^d = 2^d*2^d by rw [←Nat.mul_pow]] at a
  have t := Nat.mul_le_mul_left 2 a
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos d)
  calc
    _ = 2*(9*(2^d*2^d)) := by grind
    _ ≤ _ := t
    _ = 2*(2^d*A.length) + 2*fee S M := Nat.mul_add ..
    _ ≤ 2*(2^d*A.length) + _ := Nat.add_le_add_left b _
    _ = _ := by grind

theorem threshold (h : Mixed (A++S) M) (p : Pairs A)
    (u : 2*(DawnMix.cost S + DawnMix.cost M) + debt S ≤
      2*(S.length + M.length + 2^d)) :
    2^(d+3) ≤ (A++S).length + M.length := by
  have := variablePrice h p
  rw [List.length_append,Nat.pow_add]
  omega

theorem joint (h : Mixed (A++S) M) (p : Pairs A)
    (u : fee S M ≤ 2^d * (S.length + M.length + 2^d)) :
    2^(d+3) ≤ (A++S).length + M.length := by
  have a := globalFee h p
  rw [show 4^d = 2^d*2^d by rw [←Nat.mul_pow]] at a
  rw [List.length_append,Nat.pow_add]
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_add,Nat.mul_add] at u ⊢
  have j : 9*(2^d*2^d) = 2^d*(2^d*2^3) + 2^d*2^d := by grind
  omega

theorem few (h : Mixed (A++S) M) (p : Pairs A) (s : Points S) (q : Points M)
    (a : total S (fun b => pairs (tail b)) ≤ 2*2^d) :
    2^(d+3) ≤ (A++S).length + M.length := by
  apply threshold h p
  have e : debt S = total S (fun b => pairs (tail b)) := by
    clear h
    induction S with
    | nil => rfl
    | cons b L ih =>
      obtain ⟨i,j,k⟩ := s b List.mem_cons_self
      have w := ih (fun y z => s y (List.mem_cons_of_mem b z))
        (by rw [total_cons] at a;omega)
      unfold debt at *
      rw [total_cons,total_cons,w,prefixSize,i,j,k,Nat.one_mul]
  rw [pointPrice s,pointPrice q,e]
  omega

/-- Variable-activity exact analogue of the nine projected instances
in the point-mask case. No lower-dimensional conjecture is used. -/
theorem pointMasks (h : Mixed A M) (p : Pairs A) (q : Points M) :
    9*2^d ≤ A.length + M.length := by
  have y := variablePrice (A:=A) (S:=[]) (M:=M) (by simpa using h) p
  rw [pointPrice q,pointPrice (A:=[]) (by intro b v; contradiction),
    show debt ([] : List (Box (d+3))) = 0 by rfl,List.length_nil] at y
  omega

end Ternary.EmberPattern
