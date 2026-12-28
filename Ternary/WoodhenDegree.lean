import Ternary.KokakoBound

/-! Rank counts at one specified pair direction. -/
namespace Ternary.Woodhen
open Lower Chart
set_option maxHeartbeats 2510000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {d : Nat} {A U : List (Box (d+1))}

def D (L : List (Box d)) (k : Nat) (i : Fin d) :=
  total L (fun b => if pairs b=k then isPair (axis b i) else 0)

theorem degree_sum (L : List (Box d)) (k : Nat) :
    sumI (D L k) = k*C L k := by
  induction L with
  | nil => unfold D; simp [C,total,sumI_zero]
  | cons b L ih =>
    unfold D C at *
    simp only [total_cons,sumI_add,ih]
    by_cases h : pairs b=k
    · simp [h,sumI_pairs,Nat.mul_add]
    · simp [h,sumI_zero]

theorem degree_le (L : List (Box d)) (k : Nat) (i : Fin d) :
    D L k i ≤ C L k := by
  apply total_le
  intro b _
  split
  · cases axis b i <;> simp [isPair]
  · exact Nat.zero_le _

theorem degree_pos (L : List (Box d)) (k : Nat) (i : Fin d)
    (b : Box d) (w : b ∈ L) (p : pairs b=k) (s : isPair (axis b i)=1) :
    0 < D L k i := by
  induction L with
  | nil => simp at w
  | cons a L ih =>
    simp only [List.mem_cons] at w
    change 0 < (if pairs a=k then isPair (axis a i) else 0) + D L k i
    rcases w with rfl|w
    · simp [p,s]; omega
    · have := ih w
      omega

theorem degree_witness (L : List (Box d)) (k : Nat) (i : Fin d)
    (h : 0<D L k i) : ∃ b ∈ L, pairs b=k ∧ isPair (axis b i)=1 := by
  induction L with
  | nil => simp [D,total] at h
  | cons a L ih =>
    change 0 < (if pairs a=k then isPair (axis a i) else 0) + D L k i at h
    by_cases z : D L k i = 0
    · rw [z,Nat.add_zero] at h
      split at h
      · exact ⟨a,List.mem_cons_self,by assumption, by
          cases e : axis a i <;> simp [e,isPair] at h ⊢⟩
      · omega
    · obtain ⟨b,w,r,t⟩ := ih (by omega)
      exact ⟨b,List.mem_cons_of_mem _ w,r,t⟩

theorem aside {s t : Fin (d+1)} (h : s≠t) :
    ∃ k, Violet.away s k=t := by
  have : s.val ≠ t.val := fun e => h (Fin.ext e)
  refine ⟨⟨if t.val<s.val then t.val else t.val-1,by split <;> omega⟩,?_⟩
  apply Fin.ext
  simp only [Violet.away]
  split <;> try split
  all_goals omega

theorem side_total (a : Side) :
    a.hit 0 + a.hit 1 + a.hit 2 = 1+isPair a := by
  cases a <;> rename_i v <;> revert v <;> decide

theorem side_le (a : Side) (v : Fin 3) : a.hit v≤1 := by
  cases a <;> simp [Side.hit] <;> split <;> omega

end Ternary.Woodhen
