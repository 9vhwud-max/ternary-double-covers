import Ternary.HazelLift

/-! A sharp rank-two price using the blank axes, and its lift through all sections. -/
namespace Ternary.Hazel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

theorem pair_price (hd : 4 ≤ d) (h : Double L) :
    18*d ≤ 3*d*C L 0 + (2*d+4)*C L 1 + 6*C L 2 := by
  have t (a b c : Nat) :
      3*d*a + (2*d+4)*b + 6*c = (3*a+2*b)*d + 4*b + 6*c := by grind
  rw [t]
  rcases bands h with ⟨a,b⟩|⟨a,b⟩|q
  · obtain ⟨s,u,v⟩ := star h a b
    have := (matching_bound h a u v).1
    rw [a,b]; omega
  · have := (shifted_square h a b).1
    rw [a,b]; omega
  rcases q with e|⟨e,p,q⟩|⟨e,p,q⟩|⟨e,p,q⟩
  · have := Nat.mul_le_mul_right d e
    omega
  all_goals rw [e]; omega

theorem primitive (hd : 5 ≤ d) (h : Double L) :
    108*d*(d-1) ≤ 6*d*(d-1)*C L 0 + (4*d+16)*(d-1)*C L 1 +
      (28*(d-1)+20)*C L 2 + 72*C L 3 := by
  cases d with
  | zero => omega
  | succ n =>
    have e (B : List (Box n)) (p : Double B) :
        18*n ≤ 3*n*C B 0 + (2*n+4)*C B 1 + 6*C B 2 + 0*C B 3 := by
      have := pair_price (by omega) p; omega
    have u := lift_four h e
    simp only [Nat.zero_mul,Nat.add_zero] at u
    rw [Nat.add_sub_cancel]
    cases n with
    | zero => omega
    | succ m =>
      rw [Nat.add_sub_cancel] at u
      have t (a b c p : Nat) :
          2*(3*(m+1)*((m+1+1)*a+2*b) + (2*(m+1)+4)*((m+1)*b+4*c)+6*(m*c+6*p)) =
            6*(m+1+1)*(m+1)*a + (4*(m+1+1)+16)*(m+1)*b + (28*(m+1)+20)*c + 72*p := by
        grind
      rw [← t,show 108*(m+1+1)*(m+1)=2*(3*(m+1+1)*(18*(m+1))) by grind]
      exact Nat.mul_le_mul_left 2 u

end Ternary.Hazel
