import Ternary.ZosteropsFlow

/-! Transfer a certified price to the two rank moments. -/
namespace Ternary.Zosterops
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

variable {A B F : Nat}



/-- The sampling rate and the noise scale may be tuned independently. -/
theorem aggregate (h : Double L) (hd : 4≤d) (r : Nat) (pr : Rate L A B F) :
    12*A*d*r*2^d ≤
      (B*(d+4)*r*d + 6*F*(d+4)*(r+d) +
        18*A*d*r*(2*bulk r+1))*L.length := by
  have hp := pool_joint r h (P:=d+4) (Q:=d) pr (by omega) (by omega) (by omega) (by omega)
  have he : (d+4+3*d)^d = 2^d * blockMass d := by
    rw [blockMass,←Nat.mul_pow]
    congr 1; omega
  rw [he] at hp
  have hm := Nat.mul_le_mul_left
    (2*fixedRate F (d+4)*(r+d) + orderRate A d*r*(2*bulk r+1)) (mass_bound L)
  have hk := Nat.mul_le_mul_left (rankRate B (d+4)*r) (rank_bound L)
  apply Nat.le_of_mul_le_mul_left _
    (show 0 < blockMass d from Nat.pow_pos (by omega))
  unfold orderRate rankRate fixedRate at *
  grind

end Ternary.Zosterops
