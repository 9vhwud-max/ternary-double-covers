import Ternary.KiteSparse
import Ternary.KiteEight
import Ternary.KiteFace
import Ternary.KiteFar
import Ternary.KiteCoreMerge

/-! The new bounds apply before choosing a minimum witness. -/
namespace Ternary.Kite
open DawnMix HaloClip
set_option maxHeartbeats 2600000
variable {d : Nat} {A M W R N : List (Box (d+3))}

theorem low (h : Mixed A M) (p : A.length+M.length ≤ 2^(d+3))
    (big : 51 ≤ d+3) (few : A.length ≤ 2^(2*((d+3)/17))) :
    2^((d+3)/17)*overlapMass A M ≤
      (2^((d+3)/17)+2048)*(A.length+M.length)^2 := by
  have := Nat.div_add_mod (d+3) 17
  have := Nat.mod_lt (d+3) (show 0<17 by decide)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Iris.prefixMass _ _).1)
    (sparseEnergy h p (by omega) (by omega) (by omega) few)

theorem stable (h : Mixed A M) (p : A.length+M.length ≤ 2^(d+3))
    (big : 51 ≤ d+3) (few : A.length ≤ 2^(2*((d+3)/17))) (t : Jade.Peel M W R N)
    (c : Nat) (kept : A.length+M.length ≤ c*W.length) :
    2^((d+3)/17)*overlapMass W [] ≤
      (2^((d+3)/17)+2048)*c^2*W.length^2 := by
  have f := Nat.le_trans (Nat.mul_le_mul_left _ (t.bounds (A:=A)).2) (low h p big few)
  rw [Nat.mul_assoc _ (c^2),←Nat.mul_pow]
  exact Nat.le_trans f (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left kept 2))

theorem concentratedFloor (h : Mixed A M) (big : 204 ≤ d+3)
    (few : A.length ≤ 2^(2*((d+3)/17))) (t : Jade.Peel M W R N)
    (c : Nat) (kept : A.length+M.length ≤ c*W.length)
    (high : 3*c^2*W.length^2 < 2*overlapMass W []) :
    2^(d+3) < A.length+M.length := by
  apply Nat.lt_of_not_ge;intro p
  have e := stable h p (by omega) few t c kept
  have l : 4096 ≤ 2^((d+3)/17) :=
    Nat.pow_le_pow_right (by decide : 0<2) (show 12 ≤ (d+3)/17 by omega)
  have := Nat.mul_le_mul_right (c^2*W.length^2) l
  have := Nat.mul_lt_mul_of_pos_left high (Nat.two_pow_pos ((d+3)/17))
  grind

/-- A unit gap forces eight ordinary occurrences. If a retained mask
list has a large share and high overlap then many more are necessary. -/
theorem oneAway (h : Mixed A M) (one : A.length+M.length+1 = 2^(d+3))
    (big : 204 ≤ d+3) (t : Jade.Peel M W R N) (c : Nat)
    (kept : A.length+M.length ≤ c*W.length) :
    8 ≤ A.length ∧ (2^(2*((d+3)/17)) < A.length ∨
      2*overlapMass W [] ≤ 3*c^2*W.length^2) := by
  refine ⟨eight h (by omega),?_⟩
  rcases Nat.lt_or_ge (2^(2*((d+3)/17))) A.length with a|a
  · exact Or.inl a
  right
  apply Nat.le_of_not_gt;intro v
  have := concentratedFloor h big a t c kept v;omega

end Ternary.Kite
