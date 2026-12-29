import Ternary.PiculetClash

/-! Reversal of a negative value for a whole disjoint list of signed cylinders. -/
namespace Ternary.Piculet
open Lower Chart
set_option maxHeartbeats 3070000
set_option maxRecDepth 4096

open Greylag Rosella
variable {n : Nat} {I : Type}
variable {R : List (Row I)} {X Y : Path I}

theorem score_perm (R : List (Row I)) (e : X.Perm Y) : score R X=score R Y := by
  induction R with
  | nil => rfl
  | cons y R ih => rw [score,score,permute y e,ih]

theorem score_line (R : List (Row I)) (X : Path I) (i : I) :
    total4 (fun v => score R ((i,v)::X))=2*score R X := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    have t := divide r X i
    simp only [total4,score] at *
    omega

theorem envelope (c : R.Pairwise Clash) (m : Complete X) : -1≤score R X ∧ score R X≤1 := by
  by_cases z : score R X=0
  · omega
  obtain ⟨r,a,t⟩ := visible z
  rw [only c m a t]
  have := bounded r X;omega

theorem reversal [DecidableEq I] (c : R.Pairwise Clash) (s : Valid X)
    (m : Complete X) (z : score R X= -1) :
    ∃ i, (i,none)∈X ∧ ∀ v, score R (Trogon.replaceStar X i v)=1 := by
  obtain ⟨r,a,t⟩ := visible (R:=R) (X:=X) (by omega)
  rw [only c m a t] at z
  obtain ⟨i,b,p⟩ := raise r s z
  refine ⟨i,b,?_⟩
  intro v
  rw [only c (complete_after m i v) a (by rw [p];decide)]
  exact p v

end Ternary.Piculet
