import Ternary.MatchLift

/-! A rank-three box missing the centre contains one complete matched
pair. The two orientations both contribute to the sum over axes. -/
namespace Ternary.Joint
open Lower Chart
variable {L : List (Box 5)} {s : Fin 5} {f : Fin 5 → Fin 5}

private def pin (j i : Fin 5) : Nat := if i=j then 1 else 0

private theorem pin_sum (j : Fin 5) : sumI (pin j) = 1 := sumI_delta j

private theorem counted (hm : Matching L s f) (p : Fin 5 → Nat)
    (hp : ∀ i, p i ≤ 1) (hs : p s = 0) (he : sumI p = 3) :
    sumI (fun i => if p i = 1 ∧ p (f i) = 1 then 1 else 0) = 2 := by
  have five : sumI (fun _ : Fin 5 => 1) = 5 := rfl
  obtain ⟨j,hj,hz⟩ : ∃ j, j ≠ s ∧ p j = 0 := by
    apply Classical.byContradiction
    intro hn
    have h := sumI_mono (fun i => show 1 ≤ p i + pin s i by
      by_cases e : i=s
      · simp [pin,e]
      · have hh : p i ≠ 0 := fun t => hn ⟨i,e,t⟩
        simp only [pin]; omega)
    rw [five,sumI_add,pin_sum,he] at h
    omega
  have hit (i : Fin 5) : p i = 1 ↔ i ≠ s ∧ i ≠ j := by
    constructor
    · intro e; exact ⟨fun h => by rw [h,hs] at e; contradiction,
        fun h => by rw [h,hz] at e; contradiction⟩
    rintro ⟨a,b⟩
    by_cases e : p i = 0
    · have h := sumI_mono (fun t => show p t + pin i t + pin j t + pin s t ≤ 1 by
        have := hp t
        unfold pin; grind)
      rw [five,sumI_add,sumI_add,sumI_add,pin_sum,pin_sum,pin_sum,he] at h
      omega
    · have := hp i; omega
  have fix := (hm.2.1 s).mpr rfl
  have diff : f j ≠ j := fun e => hj ((hm.2.1 j).mp e)
  have inv := hm.1
  have ff (i k : Fin 5) : f i = k ↔ i = f k :=
    ⟨fun e => by rw [← e,inv],fun e => by rw [e,inv]⟩
  have equal : (fun i =>
      (if p i = 1 ∧ p (f i) = 1 then 1 else 0) + pin s i + pin j i + pin (f j) i) =
      fun _ => 1 := by
    funext i
    simp only [hit,ne_eq,ff i,fix,pin]
    grind
  have h := congrArg sumI equal
  rw [five,sumI_add,sumI_add,sumI_add,pin_sum,pin_sum,pin_sum] at h
  omega

theorem O_eq (hm : Matching L s f) : sumI (fun i => O L s i (f i)) = 2*N L s := by
  unfold O N
  rw [sumI_swap,← total_scale]
  apply congrArg (total L)
  funext b
  by_cases h : pairs b = 3 ∧ isPair (axis b s) = 0
  · simp only [h.1,h.2, true_and, ite_true, Nat.mul_one]
    apply counted hm (fun i => isPair (axis b i)) _ h.2
    · rw [sumI_pairs,h.1]
    · intro i; cases axis b i <;> simp [isPair]
  · simp only [← and_assoc,h,
      false_and,ite_false,sumI_zero,Nat.mul_zero]

end Ternary.Joint
