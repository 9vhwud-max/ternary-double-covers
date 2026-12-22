import Ternary.MintEntropyRisk
import Ternary.LimeEnergy

/-! Apply the incidence budget without requiring s squared ≤ V.
The squared ordinary cost can be charged to VR instead. -/
namespace Ternary.MintEntropy
open Lower Chart DawnMix LimeEnergy
set_option maxHeartbeats 4500000
variable {D : Nat} {A M : List (Box D)}

private theorem basic (G N s m g V R : Nat) (loss : s+m+g=N)
    (a : s ≤ V) (b : s ≤ R) (c : g ≤ V) (v : G*V*R ≤ N) (w : 0 < R) :
    G*(N*m+(s+2)*(N*s)) ≤ G*(s+m)^2 + 3*N*N := by
  have := Nat.mul_le_mul_left (G*N) (Nat.mul_le_mul a b)
  have u := Nat.le_mul_of_pos_right V w
  have := Nat.mul_le_mul_left (G*N) a
  have := Nat.mul_le_mul_left (G*N) c
  have := Nat.mul_le_mul_left (G*N) u
  have := congrArg (G*(s+m) * ·) loss
  have := Nat.mul_le_mul_left (G*g) (show s+m≤N by omega)
  have := Nat.mul_le_mul_left N v
  grind

private theorem excess (G N s H V R C : Nat) (a : s ≤ R)
    (b : 4*H ≤ N*V) (v : G*V*R ≤ N) (w : G*V*V ≤ 64*C) :
    G*((C*R+H+2*C*s)*H) ≤ 5*C*N*N := by
  have := Nat.mul_le_mul_left G (Nat.mul_le_mul b b)
  have := Nat.mul_le_mul_left (N*N) w
  have := Nat.mul_le_mul_left (G*C*H) a
  have := Nat.mul_le_mul_left (G*C*R) b
  have := Nat.mul_le_mul_left (C*N) v
  grind

theorem energy (h : Mixed A M) (k : Nat) (s : A.length ≤ 2^k)
    (p : A.length+M.length ≤ 2^D) (G V r : Nat) (a : 3*k*A.length ≤ V)
    (b : A.length ≤ 3^r) (v : G*V*3^r ≤ 2^D) (w : G*V*V ≤ 64*choose D r)
    (n : 2*V ≤ 2^D) (cp : 0 < choose D r) :
    G*Iris.energy (A++M) ≤ (G+32)*(A.length+M.length)^2 := by
  obtain ⟨g,e⟩ := Nat.exists_eq_add_of_le p
  have q := gap h k s (g:=g) (by omega)
  rw [Nat.mul_assoc] at a
  have u := basic G (2^D) _ _ _ V _ e.symm (by omega) b (by omega) v (Nat.pow_pos (by decide))
  have z : 4*Kite.risk M ≤ 2^D*V := by
    have := risk h k s (g:=g) (by omega)
    rw [Nat.mul_assoc 3 k] at this
    have := Nat.mul_le_mul_left (2^D) a
    omega
  have t := excess _ _ _ _ _ _ _ b z v w
  have := Nat.mul_le_mul_left (choose D r) u
  have := Nat.mul_le_mul_left G (costs A M r)
  have l : 2^D ≤ 2*(A.length+M.length) := by omega
  have := Nat.mul_le_mul_left (choose D r) (Nat.mul_le_mul l l)
  apply Nat.le_of_mul_le_mul_left _ cp
  grind

end Ternary.MintEntropy
