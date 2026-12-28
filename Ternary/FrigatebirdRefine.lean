import Ternary.FrigatebirdFour

/-! A sharper section bound keeps singleton and pair contributions separate. -/
namespace Ternary.Frigatebird
open Lower Chart
set_option maxHeartbeats 2560000
set_option maxRecDepth 4096

open Joint hiding row D
open DawnMix Hillstar Woodhen
variable {A U : List (Box 4)}

theorem refined {d : Nat} (L : List (Box (d+1)))
    (i : Fin (d+1)) (v : Fin 3) (k : Nat) :
    C (restrictList L i v) k + D L k i ≤ C L k + D L (k+1) i := by
  rw [C,restrict_total,D,C,D,← total_plus,← total_plus]
  apply total_le
  intro b _
  have s := side_le (axis b i) v
  rw [pairs_shrink b i]
  have ht : isPair (axis b i)=0 ∨ isPair (axis b i)=1 := by cases axis b i <;> simp [isPair]
  rcases ht with u|u
  · simp only [u,Nat.add_zero]
    split <;> simp <;> omega
  · simp only [u,Nat.succ.injEq]
    split <;> split <;> simp_all only [Nat.mul_one,Nat.mul_zero,Nat.zero_add] <;> omega

theorem zero_letter (h : Mixed A U) (p : Root A U) (c : C A 2=2) (i : Fin 4) :
    ∃ v, C (restrictList A i v) 1=0 := by
  have t := (counts p i).1
  have g (v) : C (restrictList A i v) 1≠1 := no_single (letter h i v) (faces p i v).1
  have := g 0
  have := g 1
  have := g 2
  have := degree_le A 2 i
  simp only [sum3] at t
  by_cases z : C (restrictList A i 0) 1=0
  · exact ⟨0,z⟩
  by_cases w : C (restrictList A i 1) 1=0
  · exact ⟨1,w⟩
  exact ⟨2,by omega⟩

end Ternary.Frigatebird
