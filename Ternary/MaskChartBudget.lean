import Ternary.MaskAimMild

/-! Two units split between owners and competitors. -/
namespace Ternary.MaskChart
open Cycle Lift
set_option maxHeartbeats 8810000
set_option maxRecDepth 8816

open Marshjay
open Larkjay (put same)
variable {d : Nat}
open MaskGate (Rule Sub bot top compare)
open MaskFace (Watch)
open MaskAim (Mild Steady)
def Budget (K : Nat) (h f : Bits d → Nat) :=
  ∀ x, K*h x+f x=2*K

theorem cap {K : Nat} {h f : Bits d → Nat} (k : 0<K) (a : Budget K h f)
    (x) : h x≤2 := by
  apply Nat.le_of_mul_le_mul_left _ k
  rw [Nat.mul_comm K 2]
  have r := a x
  omega

theorem lock {K : Nat} {h f : Bits d → Nat} (k : 0<K) (a : Budget K h f)
    (p : Steady f) (x) (i) (e : x i=false) (u : h x=2) :
    h (put x i true)=2 := by
  have m := a x
  rw [u,Nat.mul_comm K 2] at m
  have r := (p x x i e e (fun _ t => t)).1
  have b := a (put x i true)
  apply Nat.eq_of_mul_eq_mul_left k
  rw [Nat.mul_comm K 2]
  omega

end Ternary.MaskChart
