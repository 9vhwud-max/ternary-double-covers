import Ternary.MartinPoints

/-! Two simultaneous lower estimates at every noncentral vertex in dimension nine. -/
namespace Ternary.Martin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis hiding degree
variable {f : Fin d → Fin d}

open Wagtail


open Magpie
theorem base_calc {H G R U B Y : Nat} (a : H≤G+R)
    (b : B+H+U≤8) (l : 1≤H) (m : U+Y≤1) (y : Y≤B) :
    (8*H+B+2*(U*B)+Y≤
      8+7*R+2*(B*H)+4*(U*G)+4*(G*(H-1))+2*U) ∧
    (8*H+B+2*(U*B)+4*U+2*Y+1≤
      8+7*R+2*(B*H)+4*(U*G)+4*(G*(H-1))+H+B) := by
  have g := Nat.mul_le_mul_left B l
  have z : 0<G → H-1≤G*(H-1) := by
    intro p; exact Nat.le_trans (Nat.le_refl _) (Nat.le_mul_of_pos_left _ p)
  have p : 2≤G → 2*(H-1)≤G*(H-1) := fun t => Nat.mul_le_mul_right _ t
  have w : 2≤H → B*2≤B*H := fun t => Nat.mul_le_mul_left _ t
  have t : 8*H≤8+7*R+4*(G*(H-1)) := by
    by_cases e : 2≤G
    · have := p e; omega
    by_cases r : G=0
    · omega
    have := z (by omega); omega
  by_cases e : U=0
  · rw [e,Nat.zero_mul,Nat.zero_mul]; omega
  rw [show U=1 by omega,Nat.one_mul,Nat.one_mul]
  by_cases k : H=1
  · omega
  have := w (by omega)
  constructor
  · omega
  by_cases f : G=0
  · omega
  omega

end Ternary.Martin
