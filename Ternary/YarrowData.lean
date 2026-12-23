import Ternary.XylemLift
import Ternary.MatchFive
import Ternary.SevenAxes
import Ternary.Verified
import Ternary.StepNine

/-! First ranks of the sections at a putative six-dimensional minimum. -/
namespace Ternary.Yarrow
open Lower Chart Joint Xylem
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

theorem sum6 (L : List (Box 6)) (f : Nat → Nat) :
    total L (fun b => f (pairs b)) =
    f 0*C L 0 + f 1*C L 1 + f 2*C L 2 + f 3*C L 3 + f 4*C L 4 + f 5*C L 5 +
    f 6*C L 6 := by
  unfold C
  simp only [← total_scale, ← total_plus]
  apply congrArg (total L)
  funext b
  have := pairs_le b
  have hx : pairs b = 0 ∨ pairs b = 1 ∨ pairs b = 2 ∨
      pairs b = 3 ∨ pairs b = 4 ∨ pairs b = 5 ∨ pairs b = 6 := by omega
  rcases hx with e|e|e|e|e|e|e <;> simp [e]

theorem size6 (L : List (Box 6)) :
    C L 0 + C L 1 + C L 2 + C L 3 + C L 4 + C L 5 + C L 6 = L.length := by
  simpa only [total_const,Nat.one_mul] using (sum6 L (fun _ => 1)).symm

theorem vol6 {L : List (Box 6)} (h : Double L) :
    C L 0 + 2*C L 1 + 4*C L 2 + 8*C L 3 + 16*C L 4 + 32*C L 5 +
      64*C L 6 = 1458 := by
  have eq := Chart.volume h
  rw [sum6 L (fun j => 2^j)] at eq
  simp only [Nat.pow_zero,Nat.one_mul] at eq
  exact eq

theorem layers5 {L : List (Box 5)} (h : Double L) :
    6 ≤ 3*C L 0 + 2*C L 1 ∧
    90 ≤ 15*C L 0 + 14*C L 1 + 6*C L 2 ∧
    90 ≤ 5*C L 0 + 6*C L 1 + 5*C L 2 + 3*C L 3 := by
  have test (f : List Nat) : allWeight 5 (fun t => 50400*coeff f t) 0 ≤
      total L (fun b => Step.budget 5 (coeff f) (pairs b)) := Step.layer (coeff f) h
  simp only [sum5 L (Step.budget 5 _)] at test
  refine ⟨?_,?_,?_⟩
  · have hh : 50400 ≤ 25200*C L 0 + 16800*C L 1 + 0*C L 2 + 0*C L 3 + 0*C L 4 + 0*C L 5 :=
      test [0,0,0,0,0,1]
    omega
  · have hh : 756000 ≤ 126000*C L 0 + 117600*C L 1 + 50400*C L 2 + 0*C L 3 + 0*C L 4 + 0*C L 5 :=
      test [0,0,0,0,1]
    omega
  · have hh : 4536000 ≤ 252000*C L 0 + 302400*C L 1 + 252000*C L 2 + 151200*C L 3 + 0*C L 4 + 0*C L 5 :=
      test [0,0,0,1]
    omega

theorem layers6 {L : List (Box 6)} (h : Double L) :
    6 ≤ 3*C L 0 + 2*C L 1 ∧
    54 ≤ 9*C L 0 + 8*C L 1 + 3*C L 2 := by
  have test (f : List Nat) : allWeight 6 (fun t => 50400*coeff f t) 0 ≤
      total L (fun b => Step.budget 6 (coeff f) (pairs b)) := Step.layer (coeff f) h
  simp only [sum6 L (Step.budget 6 _)] at test
  refine ⟨?_,?_⟩
  · have hh : 50400 ≤ 25200*C L 0 + 16800*C L 1 + 0*C L 2 + 0*C L 3 + 0*C L 4 + 0*C L 5 + 0*C L 6 :=
      test [0,0,0,0,0,0,1]
    omega
  · have hh : 907200 ≤ 151200*C L 0 + 134400*C L 1 + 50400*C L 2 + 0*C L 3 + 0*C L 4 + 0*C L 5 + 0*C L 6 :=
      test [0,0,0,0,0,1]
    omega

theorem sparse {d : Nat} {L : List (Box d)} (h : Double L) (hd : 4 ≤ d) :
    (C L 0 = 0 → C L 1 = 3 → 2*(d-1) ≤ C L 2) ∧
    (C L 0 = 0 → C L 1 = 5 → 2*(d-2) ≤ C L 2) ∧
    (C L 0 = 0 → C L 1 = 7 → d-1 ≤ C L 2) := by
  refine ⟨?_,fun a => (sparse_axes h a).1,fun a b => seven_axes h a b hd⟩
  intro a b
  obtain ⟨_,hs,ho⟩ := Joint.star h a b
  exact (matching_bound h a hs ho).1

end Ternary.Yarrow
