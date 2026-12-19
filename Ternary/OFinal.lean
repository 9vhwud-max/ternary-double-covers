import Ternary.OEq

namespace Ternary.Joint
open Lower Chart

theorem O_final {L : List (Box 5)} {s : Fin 5} {f : Fin 5 → Fin 5}
    (hm : Matching L s f)
    (ho : ∀ i, i≠s → O L s i (f i) = 0 ∨ O L s i (f i) = 3 ∨ 5 ≤ O L s i (f i)) :
    N L s ≠ 4 := by
  intro hn
  let p (i : Fin 5) := O L s i (f i)
  have he : sumI p = 8 := (O_eq hm).trans (by rw [hn])
  have mult (i : Fin 5) : p i % 3 = 0 := by
    by_cases hi : i = s
    · subst i
      have e : p s = 0 := by
        unfold p O
        have z (x : Box 5) : ¬(pairs x = 3 ∧ isPair (axis x s) = 0 ∧
            isPair (axis x s) = 1 ∧ isPair (axis x (f s)) = 1) := by omega
        simp only [z,ite_false,total_const,Nat.zero_mul]
      rw [e]
    have hne : f i ≠ i := fun e => hi ((hm.2.1 i).mp e)
    have hf : p (f i) = p i := by unfold p; rw [hm.1, O_symm L s (f i)]
    have h := sumI_mono (fun t => show
        p i*(if t=i then 1 else 0) + p i*(if t=f i then 1 else 0) ≤ p t by
      by_cases e : t=i
      · subst t; simp [Ne.symm hne]
      by_cases g : t=f i
      · subst t; simp [hne,hf]
      simp [e,g])
    rw [sumI_add,sumI_mul,sumI_mul,sumI_delta,sumI_delta,he] at h
    have : p i = 0 ∨ p i = 3 ∨ 5 ≤ p i := ho i hi
    omega
  have e : sumI p % 3 = 0 := by
    change (p 0+(p 1+(p 2+(p 3+(p 4+0))))) % 3 = 0
    have := mult 0
    have := mult 1
    have := mult 2
    have := mult 3
    have := mult 4
    omega
  omega

end Ternary.Joint
