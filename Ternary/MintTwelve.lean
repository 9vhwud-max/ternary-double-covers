import Ternary.MintChain
import Ternary.MintEleven

/-! Twelve ordinary occurrences cannot sustain even a single missing unit. -/
namespace Ternary.Mint
open Lower Chart DawnMix CometCore JadeDist
variable {D : Nat} {A M : List (Box D)}

theorem twelveFloor (h : Mixed A M) (small : A.length ≤ 12) :
    2^D ≤ A.length+M.length := by
  apply Nat.le_of_not_gt;intro bad
  have s : A.length=12 := by
    have : ¬ A.length ≤ 11 := fun k => Nat.not_lt_of_ge (elevenFloor h k) bad
    omega
  have q := MintChain.upper (L := A) (fun t => by have := h t;omega)
    (cleanTwelve h s bad) (by omega)
  have l := Lime.demand h (k:=1) (by omega)
  rw [s,show MintDual.basic 12=207 by rfl,Nat.mul_comm _ 207] at q
  rw [s] at l
  have := Nat.two_pow_pos D;omega

theorem thirteen (h : Mixed A M) (bad : A.length+M.length < 2^D) : 13 ≤ A.length :=
  Nat.le_of_not_gt fun k => Nat.not_lt_of_ge (twelveFloor h (by omega)) bad

theorem firstThirteen (bad : ¬ ∀ D, Ordinary D) :
    ∃ d, 0 < d ∧ (∀ r, r < d+3 → Floor r) ∧
    ∃ B N : List (Box (d+3)), Tight B N ∧ 13 ≤ B.length ∧ B.length+N.length < 8*2^d := by
  obtain ⟨d,p,lo,B,N,h,b⟩ := Jade.first bad
  refine ⟨d,p,lo,B,N,h,?_,b⟩
  apply thirteen h.1.1
  rw [show 2^(d+2+1)=8*2^d by rw [show d+2+1=d+3 by omega,Nat.pow_add,Nat.mul_comm]]
  exact b

end Ternary.Mint
