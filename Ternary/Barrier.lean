import Ternary.Recursion

/-!
A synthetic profile saturating the *method*, not a double cover.
It passes every layer inequality from a Majorant and the first two
moments used by the scalar slice recursion in dimension eight.
-/
namespace Ternary.Chart

def trial (g : Nat → Nat) : Nat :=
  2*g 0 + 18*g 2 + 25*g 3 + 59*g 4 + 52*g 5 + 48*g 6 + 32*g 7 + 12*g 8

theorem trial_moments :
    trial (fun _ => 1) = 248 ∧ trial (fun k => 2^k) = 13122 ∧
      trial (fun k => 8+k) = 3199 := by decide

-- Use diagonal local inequalities r=q only. Each row pays its occupied
-- mass at t and the remaining deficit at t+1. In the mixed column,
-- the indicated number of incidences uses the larger of two consecutive q's.
private theorem row0 (s : Majorant 8) :
    393660*s.F 0 + 436080*s.F 1 ≤
      2*s.K 0 0 + 72*s.K 2 0 + 200*s.K 3 0 + 944*s.K 4 0 + 1664*s.K 5 0 + 3072*s.K 6 0 + 4096*s.K 7 0 + 3072*s.K 8 0 := by
  -- k=7: 2648 choices of 3 and 1448 of 4.
  have h00 := s.localCap 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
  have h22 := s.localCap 0 2 2 2 (by decide) (by decide) (by decide) (by decide)
  have h32 := s.localCap 0 3 2 2 (by decide) (by decide) (by decide) (by decide)
  have h43 := s.localCap 0 4 3 3 (by decide) (by decide) (by decide) (by decide)
  have h53 := s.localCap 0 5 3 3 (by decide) (by decide) (by decide) (by decide)
  have h63 := s.localCap 0 6 3 3 (by decide) (by decide) (by decide) (by decide)
  have h73 := s.localCap 0 7 3 3 (by decide) (by decide) (by decide) (by decide)
  have h74 := s.localCap 0 7 4 4 (by decide) (by decide) (by decide) (by decide)
  have h84 := s.localCap 0 8 4 4 (by decide) (by decide) (by decide) (by decide)
  simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at *
  omega

private theorem row1 (s : Majorant 8) :
    613680*s.F 1 + 718800*s.F 2 ≤
      16*s.K 0 1 + 432*s.K 2 1 + 1000*s.K 3 1 + 3776*s.K 4 1 + 4992*s.K 5 1 + 6144*s.K 6 1 + 4096*s.K 7 1 := by
  -- k=5: 4240 choices of 3 and 752 of 4.
  have h00 := s.localCap 1 0 0 0 (by decide) (by decide) (by decide) (by decide)
  have h22 := s.localCap 1 2 2 2 (by decide) (by decide) (by decide) (by decide)
  have h33 := s.localCap 1 3 3 3 (by decide) (by decide) (by decide) (by decide)
  have h43 := s.localCap 1 4 3 3 (by decide) (by decide) (by decide) (by decide)
  have h53 := s.localCap 1 5 3 3 (by decide) (by decide) (by decide) (by decide)
  have h54 := s.localCap 1 5 4 4 (by decide) (by decide) (by decide) (by decide)
  have h64 := s.localCap 1 6 4 4 (by decide) (by decide) (by decide) (by decide)
  have h74 := s.localCap 1 7 4 4 (by decide) (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at *
  omega

private theorem row2 (s : Majorant 8) :
    505920*s.F 2 + 546720*s.F 3 ≤
      56*s.K 0 2 + 1080*s.K 2 2 + 2000*s.K 3 2 + 5664*s.K 4 2 + 4992*s.K 5 2 + 3072*s.K 6 2 := by
  -- k=5: 2736 choices of 3 and 2256 of 4.
  have h00 := s.localCap 2 0 0 0 (by decide) (by decide) (by decide) (by decide)
  have h22 := s.localCap 2 2 2 2 (by decide) (by decide) (by decide) (by decide)
  have h33 := s.localCap 2 3 3 3 (by decide) (by decide) (by decide) (by decide)
  have h43 := s.localCap 2 4 3 3 (by decide) (by decide) (by decide) (by decide)
  have h53 := s.localCap 2 5 3 3 (by decide) (by decide) (by decide) (by decide)
  have h54 := s.localCap 2 5 4 4 (by decide) (by decide) (by decide) (by decide)
  have h64 := s.localCap 2 6 4 4 (by decide) (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at *
  omega

private theorem row3 (s : Majorant 8) :
    269760*s.F 3 + 245280*s.F 4 ≤
      112*s.K 0 3 + 1440*s.K 2 3 + 2000*s.K 3 3 + 3776*s.K 4 3 + 1664*s.K 5 3 := by
  -- k=3: 672 choices of 2 and 1328 of 3.
  have h00 := s.localCap 3 0 0 0 (by decide) (by decide) (by decide) (by decide)
  have h22 := s.localCap 3 2 2 2 (by decide) (by decide) (by decide) (by decide)
  have h32 := s.localCap 3 3 2 2 (by decide) (by decide) (by decide) (by decide)
  have h33 := s.localCap 3 3 3 3 (by decide) (by decide) (by decide) (by decide)
  have h43 := s.localCap 3 4 3 3 (by decide) (by decide) (by decide) (by decide)
  have h53 := s.localCap 3 5 3 3 (by decide) (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at *
  omega

private theorem row4 (s : Majorant 8) :
    94920*s.F 4 + 68400*s.F 5 ≤
      140*s.K 0 4 + 1080*s.K 2 4 + 1000*s.K 3 4 + 944*s.K 4 4 := by
  -- k=4: 152 choices of 2 and 792 of 3.
  have h00 := s.localCap 4 0 0 0 (by decide) (by decide) (by decide) (by decide)
  have h22 := s.localCap 4 2 2 2 (by decide) (by decide) (by decide) (by decide)
  have h32 := s.localCap 4 3 2 2 (by decide) (by decide) (by decide) (by decide)
  have h42 := s.localCap 4 4 2 2 (by decide) (by decide) (by decide) (by decide)
  have h43 := s.localCap 4 4 3 3 (by decide) (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at *
  omega

private theorem row5 (s : Majorant 8) :
    22320*s.F 5 + 11280*s.F 6 ≤
      112*s.K 0 5 + 432*s.K 2 5 + 200*s.K 3 5 := by
  -- k=2: 136 choices of 1 and 296 of 2.
  have h00 := s.localCap 5 0 0 0 (by decide) (by decide) (by decide) (by decide)
  have h21 := s.localCap 5 2 1 1 (by decide) (by decide) (by decide) (by decide)
  have h22 := s.localCap 5 2 2 2 (by decide) (by decide) (by decide) (by decide)
  have h32 := s.localCap 5 3 2 2 (by decide) (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at *
  omega

private theorem row6 (s : Majorant 8) :
    3840*s.F 6 + 960*s.F 7 ≤
      56*s.K 0 6 + 72*s.K 2 6 := by
  -- k=2: 48 choices of 1 and 24 of 2.
  have h00 := s.localCap 6 0 0 0 (by decide) (by decide) (by decide) (by decide)
  have h21 := s.localCap 6 2 1 1 (by decide) (by decide) (by decide) (by decide)
  have h22 := s.localCap 6 2 2 2 (by decide) (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at *
  omega

private theorem row7 (s : Majorant 8) :
    480*s.F 7 ≤
      16*s.K 0 7 := by
  have h00 := s.localCap 7 0 0 0 (by decide) (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at *
  omega

private theorem row8 (s : Majorant 8) :
    60*s.F 8 ≤
      2*s.K 0 8 := by
  have h00 := s.localCap 8 0 0 0 (by decide) (by decide) (by decide) (by decide)
  omega


-- Expand the two short Pascal recursions one step at a time, without
-- building exponentially large terms at the final comparison.
private theorem c0 (K : Nat → Nat) (t : Nat) :
    costWeight 0 K t =
      K t := by
  rfl

private theorem c1 (K : Nat → Nat) (t : Nat) :
    costWeight 1 K t =
      K t + K (t+1) := by
  rw [costWeight, c0, c0]
  omega

private theorem c2 (K : Nat → Nat) (t : Nat) :
    costWeight 2 K t =
      K t + 2*K (t+1) + K (t+2) := by
  rw [costWeight, c1, c1]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

private theorem c3 (K : Nat → Nat) (t : Nat) :
    costWeight 3 K t =
      K t + 3*K (t+1) + 3*K (t+2) + K (t+3) := by
  rw [costWeight, c2, c2]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

private theorem c4 (K : Nat → Nat) (t : Nat) :
    costWeight 4 K t =
      K t + 4*K (t+1) + 6*K (t+2) + 4*K (t+3) + K (t+4) := by
  rw [costWeight, c3, c3]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

private theorem c5 (K : Nat → Nat) (t : Nat) :
    costWeight 5 K t =
      K t + 5*K (t+1) + 10*K (t+2) + 10*K (t+3) + 5*K (t+4) + K (t+5) := by
  rw [costWeight, c4, c4]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

private theorem c6 (K : Nat → Nat) (t : Nat) :
    costWeight 6 K t =
      K t + 6*K (t+1) + 15*K (t+2) + 20*K (t+3) + 15*K (t+4) + 6*K (t+5) + K (t+6) := by
  rw [costWeight, c5, c5]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

private theorem c7 (K : Nat → Nat) (t : Nat) :
    costWeight 7 K t =
      K t + 7*K (t+1) + 21*K (t+2) + 35*K (t+3) + 35*K (t+4) + 21*K (t+5) + 7*K (t+6) + K (t+7) := by
  rw [costWeight, c6, c6]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

private theorem c8 (K : Nat → Nat) (t : Nat) :
    costWeight 8 K t =
      K t + 8*K (t+1) + 28*K (t+2) + 56*K (t+3) + 70*K (t+4) + 56*K (t+5) + 28*K (t+6) + 8*K (t+7) + K (t+8) := by
  rw [costWeight, c7, c7]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

private theorem a0 (K : Nat → Nat) (t : Nat) :
    allWeight 0 K t =
      K t := by
  rfl

private theorem a1 (K : Nat → Nat) (t : Nat) :
    allWeight 1 K t =
      3*K t + K (t+1) := by
  rw [allWeight, a0, a0]
  omega

private theorem a2 (K : Nat → Nat) (t : Nat) :
    allWeight 2 K t =
      9*K t + 6*K (t+1) + K (t+2) := by
  rw [allWeight, a1, a1]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

private theorem a3 (K : Nat → Nat) (t : Nat) :
    allWeight 3 K t =
      27*K t + 27*K (t+1) + 9*K (t+2) + K (t+3) := by
  rw [allWeight, a2, a2]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

private theorem a4 (K : Nat → Nat) (t : Nat) :
    allWeight 4 K t =
      81*K t + 108*K (t+1) + 54*K (t+2) + 12*K (t+3) + K (t+4) := by
  rw [allWeight, a3, a3]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

private theorem a5 (K : Nat → Nat) (t : Nat) :
    allWeight 5 K t =
      243*K t + 405*K (t+1) + 270*K (t+2) + 90*K (t+3) + 15*K (t+4) + K (t+5) := by
  rw [allWeight, a4, a4]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

private theorem a6 (K : Nat → Nat) (t : Nat) :
    allWeight 6 K t =
      729*K t + 1458*K (t+1) + 1215*K (t+2) + 540*K (t+3) + 135*K (t+4) + 18*K (t+5) + K (t+6) := by
  rw [allWeight, a5, a5]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

private theorem a7 (K : Nat → Nat) (t : Nat) :
    allWeight 7 K t =
      2187*K t + 5103*K (t+1) + 5103*K (t+2) + 2835*K (t+3) + 945*K (t+4) + 189*K (t+5) + 21*K (t+6) + K (t+7) := by
  rw [allWeight, a6, a6]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

private theorem a8 (K : Nat → Nat) (t : Nat) :
    allWeight 8 K t =
      6561*K t + 17496*K (t+1) + 20412*K (t+2) + 13608*K (t+3) + 5670*K (t+4) + 1512*K (t+5) + 252*K (t+6) + 24*K (t+7) + K (t+8) := by
  rw [allWeight, a7, a7]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

set_option maxHeartbeats 4000000 in
theorem trial_layers (s : Majorant 8) :
    allWeight 8 (fun t => 60*s.F t) 0 ≤
      trial (fun k => 2^k * costWeight (8-k) (s.K k) 0) := by
  have h0 := row0 s
  have h1 := row1 s
  have h2 := row2 s
  have h3 := row3 s
  have h4 := row4 s
  have h5 := row5 s
  have h6 := row6 s
  have h7 := row7 s
  have h8 := row8 s
  simp only [trial, a8, c8, c6, c5, c4, c3, c2, c1, c0, Nat.reduceSub, Nat.reducePow,
    Nat.zero_add]
  omega

/-- No linear combination of an arbitrary Majorant, the known scalar
seven-dimensional slice bound 133, and either sign of the volume identity
can certify 249 or more using one common per-box cap. -/
theorem method_ceiling (s : Majorant 8) {a b c cap target : Nat}
    (hcost : ∀ k : Nat, k ≤ 8 →
      2^k * costWeight (8-k) (s.K k) 0 + a*2^k + c*(8+k) ≤
        cap + b*2^k)
    (hstrict : (target-1)*cap + b*(2*3^8) <
      allWeight 8 (fun t => 60*s.F t) 0 + a*(2*3^8) + c*(3*8*133)) :
    target ≤ 248 := by
  have hsum := trial_layers s
  have h0 := hcost 0 (by decide)
  have h2 := hcost 2 (by decide)
  have h3 := hcost 3 (by decide)
  have h4 := hcost 4 (by decide)
  have h5 := hcost 5 (by decide)
  have h6 := hcost 6 (by decide)
  have h7 := hcost 7 (by decide)
  have h8 := hcost 8 (by decide)
  apply Nat.le_of_not_lt
  intro gt
  have low := Nat.mul_le_mul_right cap (show 248 ≤ target - 1 by omega)
  simp only [trial, Nat.reduceAdd,
    Nat.reduceSub, Nat.reducePow] at hsum h0 h2 h3 h4 h5 h6 h7 h8
  omega

end Ternary.Chart
