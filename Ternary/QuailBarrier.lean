import Ternary.QuailProfile

/-! All affine five-section rank tests, including signed rational prices, miss this histogram. -/
namespace Ternary.Quail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096


open Joint

def cost (L : List (Box 5)) (p : Nat → Nat) := total L (fun b => p (pairs b))

theorem exact_mix (p : Nat → Nat) :
    dot5 p = 24*(6895*cost tree p + 2536*cost splitTree p + 528*cost twist p +
      243*cost patternBoost p + 4*cost Linnet.sample p) := by
  obtain ⟨_,a0,b0,c0,t0,y0,z0⟩ := tree_ranks
  obtain ⟨_,a1,b1,c1,t1,y1,z1⟩ := splitTree_ranks
  obtain ⟨_,a2,b2,c2,t2,y2,z2⟩ := twist_ranks
  obtain ⟨_,a3,b3,c3,t3,y3,z3⟩ := boost_ranks
  obtain ⟨_,a4,b4,c4,t4,y4,z4⟩ := Linnet.sample_ranks
  have q (L) : cost L p = p 0*C L 0 + p 1*C L 1 + p 2*C L 2 +
      p 3*C L 3 + p 4*C L 4 + p 5*C L 5 := Xylem.sum5 L p
  simp only [dot5,q,
    a0,b0,c0,t0,y0,z0,
    a1,b1,c1,t1,y1,z1,
    a2,b2,c2,t2,y2,z2,
    a3,b3,c3,t3,y3,z3,
    a4,b4,c4,t4,y4,z4]
  omega

/-- Separate the two signs after clearing denominators. No finite catalogue
of valid five-dimensional tests is assumed here. -/
theorem all_five (p q : Nat → Nat) (b c : Nat)
    (valid : ∀ L : List (Box 5), Double L → b + cost L p ≤ c + cost L q) :
    244944*b + dot9 (rise p) ≤ 244944*c + dot9 (rise q) := by
  rw [descend,descend,exact_mix,exact_mix]
  have := valid tree tree_double
  have := valid splitTree splitTree_double
  have := valid twist twist_double
  have := valid patternBoost patternBoost_double
  have := valid Linnet.sample Linnet.sample_double
  omega

end Ternary.Quail
