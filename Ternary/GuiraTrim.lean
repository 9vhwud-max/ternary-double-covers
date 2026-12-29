import Ternary.GuiraWarm

/-! Removing rows with no negative factor cannot increase scores and preserves every remaining zero. -/
namespace Ternary.Guira
open Lower Chart
set_option maxHeartbeats 3180000
set_option maxRecDepth 4096

open Greylag Rosella Piculet Seabird
variable {n : Nat} {q : Crane.Cuts n → Nat} {X : Crane.Cuts n}
variable {R : List (Row (Fin n))} {r : Row (Fin n)}
def trim (R : List (Row (Fin n))) :=
  R.filter (fun r => decide (∃ i, r i=2))

theorem clear (c : R.Pairwise Clash) : (trim R).Pairwise Clash :=
  c.filter _

theorem moves {r : Row (Fin n)} (a : r∈trim R) : Mobile r := by
  unfold Mobile
  exact of_decide_eq_true (List.mem_filter.mp a).2

theorem stay (y : ∀ r∈R, Mobile r) : trim R=R := by
  apply List.filter_eq_self.mpr
  exact fun r a => decide_eq_true (y r a : ∃ i, r i=2)

theorem untrimmed (t : term r X= -1) : Mobile r := by
  induction X with
  | nil => simp [term] at t
  | cons b Y ih =>
    obtain ⟨i,v⟩ := b
    rw [term] at t
    rcases values (r i) v with z|z|z
    · rw [z,Int.zero_mul] at t;contradiction
    · rw [z,Int.one_mul] at t;exact ih t
    refine ⟨i,?_⟩
    unfold factor at z
    split at z
    · assumption
    split at z <;> split at z <;> contradiction

theorem le_score (R : List (Row (Fin n))) (X : Crane.Cuts n) :
    Piculet.score (trim R) X≤Piculet.score R X := by
  induction R with
  | nil => exact Int.le_refl _
  | cons r R ih =>
    by_cases a : ∃ i, r i=2
    · have b : trim (r::R)=r::trim R := by simp [trim,a]
      rw [b,Piculet.score,Piculet.score];omega
    have b : trim (r::R)=trim R := by simp [trim,a]
    have t : term r X≠ -1 := fun z => a (untrimmed z)
    have := bounded r X
    rw [b,Piculet.score];omega

theorem zero (c : R.Pairwise Clash) (s : Valid X) (l : X.length=n)
    (z : Oropendola.price (trim R) X=0) : Oropendola.price R X=0 := by
  have t := leaf (clear c) s l
  have w := leaf c s l
  obtain ⟨r,m,b⟩ := visible (R:=trim R) (X:=X) (by omega)
  have g := only (clear c) (complete s l) m b
  have y := only c (complete s l) (List.mem_filter.mp m).1 b
  omega

end Ternary.Guira
