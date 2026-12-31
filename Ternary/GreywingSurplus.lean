import Ternary.GreywingClassification

/-! Exact surplus for canonical integral covers. -/
namespace Ternary.Greywing
open Cycle Lift
set_option maxHeartbeats 6890000
set_option maxRecDepth 6896

open Rustywing Amberwing Sandwing Waterdove Moonlark Icewing Riverlark Firewing Frostbird
variable {d k : Nat} {x y : Pt} {g : Table}
open Starjay

theorem identity {A : List (Box d)} {B : Hue → Nat} {ws : Weights}
    (h : Displays A k B ws) :
    4*A.length=2^d*(3*k+tri B+3*plus ws) := by
  have a := measure h
  have m := h.2.2.1
  unfold weight at m
  rw [show 4*A.length=2*(2*A.length) by omega,a,←m]
  grind

theorem sharp {A : List (Box d)} {B : Hue → Nat} {ws : Weights}
    (h : Displays A k B ws) :
    2^d*(3*k) ≤ 4*A.length ∧
      (2^d*(3*k) = 4*A.length ↔ tri B=0 ∧ plus ws=0) := by
  rw [identity h]
  have t : 0<2^d := Nat.pow_pos (by decide)
  constructor
  · exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_right_inj (Nat.ne_of_gt t)]
  omega

theorem bound {A : List (Box d)} (t : 1≤d) (c : CanonicalList A)
    (h : ∀ x, tally A x=k) : 2^d*(3*k) ≤ 4*A.length := by
  obtain ⟨_,_,p,_⟩ := normal t c h
  exact (sharp p).1

theorem double_equality {A : List (Box d)} {B : Hue → Nat} {ws : Weights}
    (h : Displays A 2 B ws) :
    2*A.length=3*2^d ↔ tri B=0 ∧ plus ws=0 ∧ minus ws=1 := by
  have m := h.2.2.1
  unfold weight at m
  have e := (sharp h).2
  omega

end Ternary.Greywing
