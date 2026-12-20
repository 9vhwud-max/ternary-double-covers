import Ternary.FiberPairHigh
import Ternary.FiberPairLines

/-! Double-or-zero support formed by ternary all-pair boxes in up to five
dimensions. `L` is a list of words, encoding the omitted symbol of each
box on each axis of `I`. Repetitions are permitted. -/
namespace Ternary.FiberPair
variable {I : Ax} {L : Fam}

/-- At most ten boxes can occur, counting multiplicities. -/
theorem atMostTen (h : Valid I L) (hd : I.Nodup) (he : I.length = 5) : L.length ≤ 10 := by
  rcases (show L.length ≤ 10 ∨ L.length=11 ∨ 12≤L.length by omega) with p|p|p
  · exact p
  · exact False.elim (eleven h hd he p)
  · exact False.elim (high h hd he p)

/-- Total number of full coordinate lines is no larger than support size. -/
theorem five (h : Valid I L) (hd : I.Nodup) (he : I.length = 5) :
    full I L ≤ 16*L.length :=
  fiveTen h hd he (atMostTen h hd he)

/-- Pointwise-support formulation on one to five active axes. -/
theorem upToFive (h : Valid I L) (hd : I.Nodup) (he : I.length ≤ 5) :
    supportLines I L ≤ 2^(I.length-1)*L.length := by
  rw [supportLines_eq h hd]
  by_cases e : I.length = 5
  · rw [e]; exact five h hd e
  exact fourOrLess h hd (by omega)

def supportSize (I : Ax) (L : Fam) : Nat :=
  weight I (fun x => if 0 < freq I L x then 1 else 0)

theorem twice_supportSize (h : Valid I L) (hd : I.Nodup) :
    2 * supportSize I L = 2^I.length * L.length := by
  rw [supportSize,←wt_scale,←wt_freq I hd L]
  apply congrArg (weight I); funext x
  rcases h x with e|e <;> simp [e]

/-- Complete lines versus occupied points, both counted directly. -/
theorem supportBound (h : Valid I L) (hd : I.Nodup) (hp : 0 < I.length)
    (he : I.length ≤ 5) : supportLines I L ≤ supportSize I L := by
  have t := twice_supportSize h hd
  have p : 2^I.length = 2 * 2^(I.length-1) := by
    rw [← Nat.pow_succ',show (I.length-1).succ = I.length by omega]
  rw [p,Nat.mul_assoc] at t
  have := upToFive h hd he
  omega

end Ternary.FiberPair
