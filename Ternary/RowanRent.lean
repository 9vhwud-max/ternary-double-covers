import Ternary.QuillResult

/-! Reserve marked edges before charging rows outside an arbitrary set of axes. -/
namespace Ternary.Rowan
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


variable {d : Nat} {L : List (Box d)} {i j : Fin d}

private theorem transpose {m : Nat} (a : Fin d → Fin m → Nat) :
    sumI (fun i => sumI (a i)) = sumI (fun j => sumI (fun i => a i j)) := by
  induction d with
  | zero => simp [sumI,sumI_zero]
  | succ d ih =>
    rw [sumI,ih (fun i => a i.succ)]
    conv => rhs; arg 1; ext j; rw [sumI]
    rw [sumI_add]

/-- The two directed payments cannot use the same unit. -/
theorem local_pair (h : Double L) (ha : C L 0 = 0) (i j : Fin d) :
    fee L i j + fee L j i ≤ Xij L i j := by
  classical
  by_cases hi : Xi L i = 0
  · by_cases hj : Xi L j = 0
    · by_cases hn : i = j
      · subst j
        have e : ¬arrow L i i := by simp [arrow,Y,total_const]
        simp [fee,hi,e]
      simp only [fee,hi,hj,ite_true]
      by_cases p : arrow L i j
      · by_cases q : arrow L j i
        · simpa [p,q] using both_cost h ha hn hi hj p q
        · have := arrow_cost h ha hn hi hj p
          simp [p,q]; omega
      · by_cases q : arrow L j i
        · have he := arrow_cost h ha (Ne.symm hn) hj hi q
          rw [Xij_symm] at he
          simp [p,q]; omega
        · simp [p,q]
    · simp [fee,hi,hj]
  · by_cases hj : Xi L j = 0 <;> simp [fee,hi,hj,Xij_symm L j i]
def held (L : List (Box d)) (s : Fin d → Bool) (i j : Fin d) :=
  if s i && s j then Xij L i j else 0

noncomputable def pay (L : List (Box d)) (s : Fin d → Bool) (i j : Fin d) :=
  if s i then 0 else fee L i j

/-- Charge every edge internal to the selected set in full. -/
theorem reserve_set (h : Double L) (ha : C L 0 = 0) (s : Fin d → Bool) :
    sumI (fun k => sumI (held L s k)) + 2*sumI (fun k => sumI (pay L s k)) ≤
        2*C L 2 := by
  have b (i j : Fin d) : held L s i j + pay L s i j + pay L s j i ≤ Xij L i j := by
    have := local_pair h ha i j
    cases v : s i <;> cases w : s j <;> simp [held,pay,v,w] <;> omega
  have a := sumI_mono (fun i => sumI_mono (b i))
  simp only [sumI_add,← transpose (pay L s),sum_Xij] at a
  omega

theorem total_const_I (n : Nat) :
    sumI (fun _ : Fin d => n) = n*d := by
  induction d with
  | zero => simp [sumI]
  | succ d ih => rw [sumI,ih,Nat.mul_succ,Nat.add_comm]

private theorem two_terms (a : Fin d → Nat) (ne : i ≠ j) :
    a i + a j ≤ sumI a := by
  have h := sumI_mono (fun k => show a i * (if k=i then 1 else 0) +
      a j * (if k=j then 1 else 0) ≤ a k by
    by_cases b : k=i
    · simp [b,ne]
    by_cases c : k=j
    · simp [c,Ne.symm ne]
    simp [b,c])
  simpa only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] using h

theorem across (a : Fin d → Nat) (n : Nat) (ne : i ≠ j)
    (off : ∀ k, k ≠ i → k ≠ j → n ≤ a k) :
    n*d + a i + a j ≤ sumI a + 2*n := by
  have b := sumI_mono (fun k => show n + a i * (if k=i then 1 else 0) +
      a j * (if k=j then 1 else 0) ≤
      a k + n * (if k=i then 1 else 0) + n * (if k=j then 1 else 0) by
    by_cases e : k=i
    · simp [e,ne,Nat.add_comm]
    by_cases f : k=j
    · simp [f,Ne.symm ne,Nat.add_comm]
    simp [e,f,off k e f])
  simp only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one,total_const_I] at b
  omega

/-- Both singleton columns and the full common edge remain available together. -/
theorem two_rent (h : Double L) (ha : C L 0 = 0) (ne : i ≠ j) (r : Nat)
    (every : ∀ k, Xi L k = 0 → r ≤ sumI (fee L k)) (cap : r ≤ 2) :
    r*d + Xi L i + Xi L j + Xij L i j ≤ C L 1 + C L 2 + 2*r := by
  let s (k : Fin d) := decide (k=i ∨ k=j)
  have t := reserve_set h ha s
  have e := two_terms (fun k => sumI (held L s k)) ne
  have u := sumI_ge (held L s i) j
  have v := sumI_ge (held L s j) i
  rw [show held L s i j = Xij L i j by simp [held,s]] at u
  rw [show held L s j i = Xij L i j by simp [held,s,Xij_symm L j i]] at v
  have w := across (fun k => Xi L k + sumI (pay L s k)) r ne (by
    intro k a b
    have f : pay L s k = fee L k := by funext z; simp [pay,s,a,b]
    rw [f]
    by_cases g : Xi L k = 0
    · have := every k g; omega
    have := Xi_no_one h ha k
    omega)
  rw [sumI_add,sum_Xi] at w
  omega

theorem sparse_column (h : Double L) (ha : C L 0 = 0) (ne : i ≠ j)
    (r : Nat) (hr : r ≤ 2) (b : C L 1 + 2*r ≤ 9) :
    r*d + Xi L i + Xi L j + Xij L i j ≤ C L 1 + C L 2 + 2*r := by
  apply two_rent h ha ne r _ hr
  intro k g
  have := fee_row h ha k g
  omega

end Ternary.Rowan
