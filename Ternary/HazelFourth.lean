import Ternary.HazelTariff

/-! Cubic fourth-rank bounds stable under surplus in the third rank. -/
namespace Ternary.Hazel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

variable {n l : Nat} {A : List (Box (n+1))}

theorem nine_transfer (hd : 5 ≤ n) (h : Double A) (ok : Admissible n l)
    (a : C A 0 = 0) (b : C A 1 = 9) (c : C A 2 = 0) :
    (2*rate n l + 5*n + 1)*(n*(n-1)) ≤
      2*(rate n l + (n-2))*C A 3 + 16*C A 4 := by
  have p := lift_four h (fun B H => tariff hd (L:=B) H ok)
  rw [a,b,c] at p
  have alg (n l t e : Nat) (hd : 5 ≤ n) :
      3*(n+1)*quota n l ≤ 3*P n l*((n+1)*0+2*9) + 2*Q n l*(n*9+4*0) +
        12*rate n l*((n-1)*0+6*t) + 72*((n-2)*t+8*e) →
      (2*rate n l + 5*n + 1)*(n*(n-1)) ≤ 2*(rate n l+(n-2))*t + 16*e := by
    intro q
    have r : 3*(n+1)*quota n l = 3*P n l*((n+1)*0+2*9) + 2*Q n l*(n*9+4*0) +
        36*((2*rate n l + 5*n + 1)*(n*(n-1))) := by
      cases n with
      | zero => omega
      | succ n =>
        unfold quota P Q red rate blue
        rw [Nat.add_sub_cancel]; grind
    have s : 12*rate n l*((n-1)*0+6*t) + 72*((n-2)*t+8*e) =
        36*(2*(rate n l+(n-2))*t + 16*e) := by grind
    rw [r] at q; omega
  exact alg n l _ _ hd p

theorem six_transfer (hd : 5 ≤ n) (h : Double A) (ok : Admissible n l)
    (a : C A 0 = 6) (b : C A 1 = 0) (c : C A 2 = 0) :
    (2*rate n l + 5*(n-2))*((n+1)*n) ≤
      2*(rate n l + (n-2))*C A 3 + 16*C A 4 := by
  have p := lift_four h (fun B H => tariff hd (L:=B) H ok)
  rw [a,b,c] at p
  have r : 3*(n+1)*quota n l = 3*P n l*((n+1)*6+2*0) +
      36*((2*rate n l + 5*(n-2))*((n+1)*n)) := by
    let m := n-2
    rw [show n=m+2 by unfold m; omega]
    unfold quota P red rate
    rw [Nat.add_sub_cancel,show m+2-1=m+1 by omega]; grind
  have s (t e : Nat) : 12*rate n l*((n-1)*0+6*t) + 72*((n-2)*t+8*e) =
      36*(2*(rate n l+(n-2))*t + 16*e) := by grind
  rw [r,show n*0+4*0=0 by omega,Nat.mul_zero (2*Q n l)] at p
  have := s (C A 3) (C A 4)
  omega

end Ternary.Hazel
