import Ternary.KingrailBlocks

/-! From open address supply to the recursive gain invariant. -/
namespace Ternary.Kingrail
open Cycle Lift
set_option maxHeartbeats 6470000
set_option maxRecDepth 6476

open Palehead Maskedowl Wrenlet
variable {d : Nat}

theorem source (h : Nat) :
    (h+5)*(h+2)*2^(block h) ≤ (h+3)*(h+4)*(sites (block h)).countP gate := by
  have a := supply (d:=block h) (paid h) rfl
  rw [area] at a
  have e : (h+5)*(h+2)+2 = 2*quota h := by rw [even_quota]; grind
  have k := congrArg (fun n => n*2^(block h)) e
  rw [Nat.add_mul,Nat.mul_assoc 2 (quota h)] at k
  rw [←even_quota,Nat.mul_assoc 2 (quota h)]
  omega

theorem step (h N U A K G : Nat)
    (x : (h+5)*(h+2)*N ≤ (h+3)*(h+4)*U)
    (y : (h+4)*K*A ≤ 2*(h+2)*G) :
    (h+1+4)*(K*2)*(A*A*N) ≤ 2*(h+1+2)*(U*(2*(A*G))) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < h+2 by omega)
  calc
    _ = (h+5)*(h+2)*N * (2*K*A*A) := by grind
    _ ≤ (h+3)*(h+4)*U * (2*K*A*A) := Nat.mul_le_mul_right _ x
    _ = 2*(h+3)*U*A * ((h+4)*K*A) := by grind
    _ ≤ 2*(h+3)*U*A * (2*(h+2)*G) := Nat.mul_le_mul_left _ y
    _ = _ := by grind

def strong (P : Pack d) (h : Nat) :=
  (h+4)*2^h*2^d ≤ 2*(h+2)*total P P.keys

theorem at_node {P : Pack d} (h : Nat) (v : Valid P) (e : strong P h) :
    strong (node h (block h) P) (h+1) := by
  unfold strong at *
  rw [Nat.pow_succ,Nat.pow_add 2 (d+d),Nat.pow_add 2 d]
  exact Nat.le_trans (step h _ _ _ _ _ (source h) e)
    (Nat.mul_le_mul_left _ (Juniperwing.double h (block h) P v))

end Ternary.Kingrail
