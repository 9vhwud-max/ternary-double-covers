import Ternary.Dimensions
import Ternary.Lift

/-!
# Exact minimum in dimension four

The four layer tests below constrain the *same integer counts* of boxes
with zero through four pair sides. Combining them before rounding gives
one more box than the single linear certificate.
-/

namespace Ternary
open Lower Chart

theorem profile_four (L : List (Box 4)) :
    ∃ a b c d e : Nat, L.length = a+b+c+d+e ∧ ∀ f : Nat → Nat,
      total L (fun B => f (pairs B)) = f 0*a + f 1*b + f 2*c + f 3*d + f 4*e := by
  induction L with
  | nil => exact ⟨0,0,0,0,0,rfl,fun _ => by simp⟩
  | cons B L ih =>
    obtain ⟨a,b,c,d,e,hl,hs⟩ := ih
    have h := pairs_le B
    have hv : pairs B = 0 ∨ pairs B = 1 ∨ pairs B = 2 ∨ pairs B = 3 ∨ pairs B = 4 := by omega
    rcases hv with hv|hv|hv|hv|hv
    · refine ⟨a+1,b,c,d,e,by simp [hl]; omega,fun f => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega
    · refine ⟨a,b+1,c,d,e,by simp [hl]; omega,fun f => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega
    · refine ⟨a,b,c+1,d,e,by simp [hl]; omega,fun f => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega
    · refine ⟨a,b,c,d+1,e,by simp [hl]; omega,fun f => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega
    · refine ⟨a,b,c,d,e+1,by simp [hl, Nat.add_assoc],fun f => ?_⟩
      rw [total_cons, hv, hs, Nat.mul_succ]; omega

private theorem integer_four (a b c d e : Nat)
    (vol : 1*a + 2*b + 4*c + 8*d + 16*e = 162)
    (t₂ : 12960 ≤ 720*a + 960*b + 1040*c + 720*d + 0*e)
    (t₂' : 6480 ≤ 360*a + 480*b + 480*c + 400*d + 0*e)
    (t₃ : 1440 ≤ 240*a + 240*b + 120*c + 0*d + 0*e)
    (t₄ : 60 ≤ 30*a + 20*b + 0*c + 0*d + 0*e) :
    21 ≤ a+b+c+d+e := by
  omega

theorem four {L : List (Box 4)} (h : Double L) : 21 ≤ L.length := by
  obtain ⟨a,b,c,d,e,hl,hs⟩ := profile_four L
  have hv := volume h
  rw [hs (fun j => 2^j)] at hv
  have test (f m : List Nat) := layer_sum h f m
  simp only [hs (costs 4 0 _ _)] at test
  rw [hl]
  exact integer_four a b c d e hv (test [0,0,4] [0,5]) (test [0,0,2] [0,5])
    (test [0,0,0,2] [0,0,5]) (test [0,0,0,0,1] [])

theorem four_exact : Realized 4 21 ∧ ∀ L : List (Box 4), Double L → 21 ≤ L.length :=
  ⟨lift_bound three_pairs (j := 3) (by decide), fun _ => four⟩

end Ternary
