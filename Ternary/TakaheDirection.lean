import Ternary.AracariThrough

/-! A unique ordinary square through an axis is impossible without lower ranks. -/
namespace Ternary.Takahe
open Lower Chart
set_option maxHeartbeats 2540000
set_option maxRecDepth 4096

open Joint hiding row D
open DawnMix Hillstar Woodhen
variable {d : Nat} {A U : List (Box (d+1))}

theorem bound (L : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) (k : Nat) :
    C (restrictList L i v) k ≤ C L k + D L (k+1) i := by
  rw [C,restrict_total,C,D,← total_plus]
  apply total_le
  intro b _
  have s := side_le (axis b i) v
  rw [pairs_shrink b i]
  by_cases q : pairs (shrink b i)=k
  · simp only [q,ite_true,Nat.mul_one]
    have ht : isPair (axis b i)=0 ∨ isPair (axis b i)=1 := by cases axis b i <;> simp [isPair]
    rcases ht with u|u <;> simp only [u,Nat.add_zero,ite_true] <;> omega
  · simp [q]

theorem square_direction {S M : List (Box (d+1+1))} (h : Mixed S M)
    (a : C S 0=0) (b : C S 1=0) (i : Fin (d+1+1)) :
    D S 2 i≠1 := by
  intro x
  have u (v) : C (restrictList S i v) 1=0 := by
    have p := points S i v
    have t := bound S i v 1
    simp only [Nat.reduceAdd] at t
    have := no_single (letter h i v) (by omega)
    omega
  have f := fixed S i 1
  have := degree_le S 1 i
  simp only [u,sum3,Nat.reduceAdd] at f
  omega

/-- A line on the retained axes was either already there or came
from a square. Only the latter can be reused in two children. -/
theorem one_copy (L : List (Box (d+1))) (i : Fin (d+1)) (k : Fin d) :
    sum3 (fun v => D (restrictList L i v) 1 k) ≤
      D L 1 (Violet.away i k)+2*D L 2 i := by
  simp only [sum3,D,restrict_total,Nat.two_mul,← total_plus]
  apply total_le
  intro b _
  simp only [Violet.away_axis,pairs_shrink b i,← Nat.add_mul,side_total]
  by_cases p : pairs (shrink b i)=1
  · simp only [p,ite_true]
    have u : isPair (axis b (Violet.away i k))≤1 := by cases axis b (Violet.away i k) <;> simp [isPair]
    have g : isPair (axis b i)=0 ∨ isPair (axis b i)=1 := by cases axis b i <;> simp [isPair]
    rcases g with e|e <;> simp [e] <;> omega
  · simp [p]

end Ternary.Takahe
