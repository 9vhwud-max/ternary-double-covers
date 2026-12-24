import Ternary.LyraOptimal
import Ternary.LinnetRepair

/-! A smaller common denominator for the explicit bounds through dimension 28. -/
namespace Ternary.Lyra
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Larch

def G := 52389924889302000

set_option maxHeartbeats 19000000 in
private theorem small : ∀ k x : Fin 29, 0<x.val → x.val≤k.val →
    72*G*v k.val*(v k.val+1) = rate G k.val / x.val * x.val * den k.val := by
  decide +kernel

def special : Scheme where
  g := G
  score k := if k≤28 then rate G k else outside G k
  admissible k x a b := by
    split
    · next h => exact Nat.le_of_eq (small ⟨k,by omega⟩ ⟨x,by omega⟩ a b)
    exact outside_ok _ _ _ a b

def budget (d : Nat) (F : Nat → Nat) (k : Nat) :=
  2^k * costWeight (d-k) (fun t => 72*G*F t + F (t+1)*special.score k) 0

def charge {d : Nat} (q : Quote d) (f : List Nat) : Quote d :=
  ⟨fun k => q.fee k + budget d (coeff f) k,
    q.rhs + allWeight d (fun t => 144*G*coeff f t) 0,
    fun L h => by
      rw [total_plus]
      exact Nat.add_le_add (q.valid L h) (layer special (coeff f) h)⟩

end Ternary.Lyra
