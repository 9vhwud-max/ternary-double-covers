import Ternary.Joint

/-! Exact one- and two-direction marginals of the common support table. -/
namespace Ternary.Joint
open Lower Chart
variable {d : Nat}

def C (L : List (Box d)) (k : Nat) := total L (fun x => if pairs x = k then 1 else 0)

def Xi (L : List (Box d)) (i : Fin d) :=
  total L (fun x => if pairs x = 1 then isPair (axis x i) else 0)

def Xij (L : List (Box d)) (i j : Fin d) :=
  if i = j then 0 else total L (fun x =>
    if pairs x = 2 then isPair (axis x i)*isPair (axis x j) else 0)

theorem Xij_symm (L : List (Box d)) (i j : Fin d) : Xij L i j = Xij L j i := by
  unfold Xij
  simp only [eq_comm (a := i), Nat.mul_comm]

theorem sum_Xi (L : List (Box d)) : sumI (Xi L) = C L 1 := by
  unfold Xi C
  rw [sumI_swap]
  apply congrArg (total L)
  funext x
  by_cases hx : pairs x = 1
  · simp only [hx,ite_true,sumI_pairs]
  · simp only [hx,ite_false,sumI_zero]

theorem sum_Xij (L : List (Box d)) : sumI (fun i => sumI (Xij L i)) = 2*C L 2 := by
  let g (x : Box d) (i : Fin d) := if pairs x = 2 then isPair (axis x i) else 0
  have part (x : Box d) (i : Fin d) :
      sumI (fun j => if j=i then 0 else g x i * isPair (axis x j)) = g x i := by
    have e : (fun j => (if j=i then 0 else g x i * isPair (axis x j)) +
        g x i * (if j=i then 1 else 0)) = (fun j => g x i * isPair (axis x j)) := by
      funext j
      by_cases hj : j=i
      · subst j
        unfold g
        cases axis x i <;> simp [isPair]
      · simp [hj]
    have hs := congrArg sumI e
    rw [sumI_add, sumI_mul, sumI_delta, sumI_mul, sumI_pairs] at hs
    by_cases he : pairs x = 2
    · rw [he] at hs; omega
    · have : g x i = 0 := by simp [g,he]
      simp [this,sumI_zero]
  have ea (i : Fin d) : Xij L i = fun j => total L
      (fun x => if j=i then 0 else g x i * isPair (axis x j)) := by
    funext j
    by_cases he : i=j
    · subst j; simp [Xij,total_const]
    · simp [Xij,he,Ne.symm he,g]
      apply congrArg (total L); funext x; split <;> simp
  simp only [ea, sumI_swap, part, C, ← total_scale]
  apply congrArg (total L)
  funext x
  by_cases h : pairs x = 2
  · simp only [g,h,ite_true,sumI_pairs,Nat.mul_one]
  · simp [g,h,sumI_zero]

theorem freq_zero (L : List (Box d)) : freq L (zero d) = C L 0 := by
  unfold freq C
  apply congrArg (total L)
  funext x
  clear L
  induction d with
  | zero => rfl
  | succ d ih =>
    cases e : x.1 <;> simp [zero,atom,matchBit,pairs,isPair,e,ih]

theorem freq_one (L : List (Box (d+1))) (i : Fin (d+1)) :
    freq L (insert i true (zero d)) = Xi L i := by
  unfold freq Xi
  apply congrArg (total L)
  funext x
  have he := freq_zero [shrink x i]
  simp [freq,C] at he
  rw [atom_insert,he,pairs_shrink x i]
  cases axis x i <;> simp [matchBit,isPair]
  by_cases hz : pairs (shrink x i) = 1 <;> simp [hz]

theorem Xi_no_one {L : List (Box d)} (h : Double L) (ha : C L 0 = 0) (i : Fin d) :
    Xi L i ≠ 1 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n => rw [← freq_one]; exact no_one h i (by rw [freq_zero,ha])

theorem star {L : List (Box d)} (h : Double L) (ha : C L 0 = 0) (hb : C L 1 = 3) :
    ∃ s, Xi L s = 3 ∧ ∀ i, i ≠ s → Xi L i = 0 := by
  have sum : sumI (Xi L) = 3 := by rw [sum_Xi,hb]
  have pos : ∃ s, Xi L s ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    have he : Xi L = (fun _ => 0) := funext (fun i => Classical.byContradiction (fun hf => hn ⟨i,hf⟩))
    rw [he,sumI_zero] at sum
    contradiction
  obtain ⟨s,hs⟩ := pos
  have ns := Xi_no_one h ha s
  have off (i : Fin d) (hi : i ≠ s) : Xi L i = 0 := by
    have le : Xi L s + Xi L i ≤ sumI (Xi L) := by
      have he := sumI_mono (fun j => show Xi L s * (if j=s then 1 else 0) +
          Xi L i * (if j=i then 1 else 0) ≤ Xi L j by
        by_cases e : j=i
        · simp [e,hi]
        · by_cases f : j=s <;> simp [e,f,Ne.symm hi])
      simpa only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] using he
    have := Xi_no_one h ha i
    omega
  have he : Xi L = fun j => Xi L s * (if j=s then 1 else 0) := by
    funext j; by_cases e : j=s
    · simp [e]
    · simp [e,off j e]
  rw [he,sumI_mul,sumI_delta,Nat.mul_one] at sum
  exact ⟨s,sum,off⟩

end Ternary.Joint
