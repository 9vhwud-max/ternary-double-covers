import Ternary.LayerDefs

/-! A dual certificate for a finite-dimensional lower bound.
The three proof fields do not quantify over covers or windows. -/
namespace Ternary.Chart

structure Majorant (d : Nat) where
  F : Nat → Nat
  M : Nat → Nat
  K : Nat → Nat → Nat
  localCap : ∀ t k r q : Nat, t ≤ d → k ≤ d → q ≤ r → r ≤ k →
    30*F t + F (t+1)*(4*q+6*r) + M t*(q*(2*k+1)) ≤ K k t + M t*(q*(3*r))

structure Certificate (d target : Nat) extends Majorant d where
  a : Nat
  cap : Nat
  boxCap : ∀ k : Nat, k ≤ d → 2^k*(a+costWeight (d-k) (K k) 0) ≤ cap
  strict : (target-1)*cap < a*(2*3^d) + allWeight d (fun t => 60*F t) 0

end Ternary.Chart
