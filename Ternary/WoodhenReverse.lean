import Ternary.WoodhenDirection

/-! Compare the same squares in the two orders of cutting. -/
namespace Ternary.Woodhen
open Lower Chart
set_option maxHeartbeats 2510000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {d : Nat} {A U : List (Box (d+1))}

theorem child_cap (L : List (Box (d+1))) (i : Fin (d+1)) (k : Fin d)
    (v : Fin 3) :
    D (restrictList L i v) 1 k ≤ D L 1 (Violet.away i k) + D L 2 (Violet.away i k) := by
  rw [D,restrict_total,D,D,← total_plus]
  apply total_le
  intro b _
  rw [Violet.away_axis,pairs_shrink b i]
  have h := side_le (axis b i) v
  by_cases p : pairs (shrink b i)=1
  · simp only [p,ite_true]
    have hh := Nat.mul_le_mul_right (isPair (axis b (Violet.away i k))) h
    rw [Nat.one_mul] at hh
    cases s : axis b i <;> simp only [s,isPair] at hh ⊢ <;> simpa using hh
  · simp [p]

theorem child_cap_sum (L : List (Box (d+1))) (i : Fin (d+1)) (k : Fin d) :
    sum3 (fun v => D (restrictList L i v) 1 k)
      ≤ 2*(D L 1 (Violet.away i k) + D L 2 (Violet.away i k)) := by
  simp only [sum3,D,restrict_total,Nat.two_mul,← total_plus]
  apply total_le
  intro b _
  simp only [Violet.away_axis,pairs_shrink b i,← Nat.add_mul,side_total]
  by_cases p : pairs (shrink b i)=1
  · simp only [p,ite_true]
    cases axis b i <;> simp [isPair] <;> omega
  · simp [p]

/-- A point in a two-letter section either was a point on the first
cut, came from a line, or is still a line on the reverse cut. -/
theorem transverse (L : List (Box (d+1+1))) {i j : Fin (d+1+1)} {k l : Fin (d+1)}
    (e : Violet.away i k=j) (r : Violet.away j l=i) (x y : Fin 3) :
    C (restrictList (restrictList L i x) k y) 0 ≤
    C (restrictList L i x) 0 + D L 1 j + D (restrictList L j y) 1 l := by
  simp only [C,D,restrict_total,← total_plus]
  apply total_le
  intro b _
  simp only [Violet.away_axis,e,r]
  have p := pairs_shrink b i
  have q := pairs_shrink b j
  have w := pairs_shrink (shrink b i) k
  rw [Violet.away_axis,e] at w
  have xi := side_le (axis b i) x
  have yj := side_le (axis b j) y
  have a : isPair (axis b i)≤1 := by cases axis b i <;> simp [isPair]
  have c : isPair (axis b j)≤1 := by cases axis b j <;> simp [isPair]
  by_cases z : pairs (shrink (shrink b i) k)=0
  · simp only [z,ite_true,Nat.mul_one]
    have u := Nat.mul_le_mul_right ((axis b j).hit y) xi
    have v := Nat.mul_le_mul_left ((axis b i).hit x) yj
    rw [Nat.one_mul] at u
    rw [Nat.mul_one] at v
    by_cases f : pairs (shrink b i)=0
    · simp only [f,ite_true,Nat.mul_one]; omega
    · by_cases g : pairs b=1
      · simp only [g,ite_true]; omega
      · have hh : isPair (axis b i)=1 := by omega
        have ss : pairs (shrink b j)=1 := by omega
        simp only [hh,ss,ite_true,Nat.mul_one]
        omega
  · simp [z]

end Ternary.Woodhen
