import Ternary.TagComparisonBalance

/-! Incompatible projections on one column. -/
namespace Ternary.TagComparison
open Cycle Lift
set_option maxHeartbeats 7690000
set_option maxRecDepth 7696

open Rustywing (Hue)
open Waterjay (coord MatrixAt)
open Amberwing (tag)
open Snowjay (word)
open Marshjay (Colors)
open Bronzejay (Six Atlas)
open Stonjay (projection)
open Woodjay (Bias tilt tilt_mass)
open Dawnfinch (total)
open Grayjay (point)
open Copperjay (rowMass BalancedPair Criterion)
variable {d : Nat}

theorem pivots {E : Hue → Hue → Prop} {a b : Hue} {p q : Bias}
    (s : SquarePlus E a b) (h : BalancedPair p q E) :
    a=p.pivot ∧ b=q.pivot := by
  have m := exact_mass s h
  refine ⟨p.tied a (left_tied p q a b m), q.tied b (left_tied q p b a ?_)⟩
  rw [Nat.add_comm,m,Nat.mul_comm]

theorem conflict {L : List (Box d)} {i j l : Fin d}
    (r : i<j) (t : i<l) {a b c e : Hue}
    (s : SquarePlus (projection L i j) a b)
    (u : SquarePlus (projection L i l) c e) (n : a≠c) (w : Fin d → Bias) :
    ¬Criterion L w := by
  intro h
  exact n ((pivots s (h i j r)).1.trans (pivots u (h i l t)).1.symm)

theorem uniform {E : Hue → Hue → Prop} {a b : Hue}
    (s : SquarePlus E a b) :
    ¬BalancedPair Tanglejay.unitBias Tanglejay.unitBias E := by
  intro h
  have t := left_tied _ _ _ _ (exact_mass s h)
  exact (by decide : ¬2*1=(3:Nat)) t

end Ternary.TagComparison
