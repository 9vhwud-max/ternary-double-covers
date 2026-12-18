import Ternary.Propagation

/-!
A check of the known 41-box upper construction in dimension five.
Numerical data: Charton, Ellenberg, Wagner & Williamson,
PatternBoost (arXiv:2411.00566), Appendix E, B1 through B41.
The construction is theirs. The lower bound below uses FourCut.
-/
namespace Ternary

private def side5 (i : Nat) : Side :=
  if i < 3 then .one ⟨i%3, by omega⟩ else .omitOne ⟨i%3, by omega⟩

private def row (a b c d e : Nat) : Box 5 :=
  (side5 a, side5 b, side5 c, side5 d, side5 e, ())

def patternBoost : List (Box 5) :=
  [
    row 0 1 5 5 2,
    row 0 1 5 4 2,
    row 0 1 4 3 2,
    row 0 1 3 3 2,
    row 1 0 2 0 5,
    row 1 0 2 0 4,
    row 1 0 2 0 3,
    row 1 0 5 5 0,
    row 1 0 5 4 0,
    row 1 0 4 3 0,
    row 1 0 3 3 0,
    row 2 2 5 5 1,
    row 2 2 5 4 1,
    row 2 2 4 3 1,
    row 2 2 3 3 1,
    row 5 4 1 3 3,
    row 5 4 5 0 3,
    row 5 4 4 3 3,
    row 5 3 2 0 2,
    row 5 3 2 2 5,
    row 5 3 2 5 5,
    row 5 3 5 2 5,
    row 5 3 5 5 5,
    row 4 5 0 1 5,
    row 4 5 0 4 5,
    row 4 5 2 0 2,
    row 4 5 3 0 5,
    row 4 5 3 3 5,
    row 4 4 0 1 4,
    row 4 4 0 4 4,
    row 4 4 2 0 1,
    row 4 4 3 1 4,
    row 4 4 3 4 4,
    row 3 5 1 3 3,
    row 3 5 5 0 3,
    row 3 5 4 3 3,
    row 3 3 0 4 4,
    row 3 3 1 1 4,
    row 3 3 2 0 1,
    row 3 3 4 1 4,
    row 3 3 3 4 4 ]

set_option maxHeartbeats 5000000 in
theorem patternBoost_double : Double patternBoost := by
  have hc : ∀ a b c d e : Fin 3, tally patternBoost (a,b,c,d,e,()) = 2 := by decide +kernel
  intro x
  exact hc x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1

theorem five_upper : Realized 5 41 := ⟨patternBoost, patternBoost_double, rfl⟩

theorem cut_five_exact (cut : FourCut) :
    Realized 5 41 ∧ ∀ L : List (Box 5), Double L → 41 ≤ L.length :=
  ⟨five_upper, fun _ => cut_to_five cut⟩

/-- The pointwise 2^d threshold through dimension eight, with the single
classification premise isolated in dimension four (proved in Exclusion). -/
theorem through_eight (cut : FourCut) {d : Nat} (hd : 1 ≤ d) (hu : d ≤ 8)
    {L : List (Box d)} (h : Double L) : 2^d < L.length := by
  by_cases he : d = 8
  · subst d
    exact Nat.lt_of_lt_of_le (by decide : 2^8 < 260) (cut_to_eight cut h)
  exact through_seven hd (by omega) h

end Ternary
