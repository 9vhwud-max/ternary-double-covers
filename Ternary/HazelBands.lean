import Ternary.HazelLow

/-! Pricing all profiles above the minimum point-and-line cost. -/
namespace Ternary.Hazel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

theorem short14 (n l : Nat) (h : 5 ≤ n) :
    4*red n l ≤ 8*blue n l + green n l*(n-4) := by
  let r := n-5
  rw [show n = r+5 by unfold r; omega,show r+5-4=r+1 by omega]
  have e : 8*blue (r+5) l + green (r+5) l*(r+1) =
      4*red (r+5) l + (24*r*r + 164*r + 92 + 4*l*r + 4*l) := by
    unfold red blue green
    grind
  rw [e]; omega

theorem short14a (n l : Nat) (h : 5 ≤ n) :
    4*red n l ≤ 2*blue n l + green n l*(n-1) := by
  let r := n-5
  rw [show n = r+5 by unfold r; omega,show r+5-1=r+4 by omega]
  have e : 2*blue (r+5) l + green (r+5) l*(r+4) =
      4*red (r+5) l + (24*r*r + 248*r + 608 + 4*l*r + 16*l) := by
    unfold red blue green
    grind
  rw [e]; omega

theorem Bands.fund {n a b c : Nat} (s : Bands n a b c) (h : 5 ≤ n) (l : Nat) :
    18*red n l ≤ (3*a+2*b)*red n l + 2*b*blue n l + green n l*c := by
  rcases s with u|⟨u,p,q⟩|⟨u,p,q⟩|⟨u,p,q⟩
  · have := Nat.mul_le_mul_right (red n l) u
    omega
  · rw [u]
    have := short10 n l h
    have := Nat.mul_le_mul_right (blue n l) (show 4 ≤ 2*b by omega)
    have := Nat.mul_le_mul_left (green n l) q
    omega
  · rw [u]
    have := short14 n l h
    have := Nat.mul_le_mul_right (blue n l) (show 8 ≤ 2*b by omega)
    have := Nat.mul_le_mul_left (green n l) q
    omega
  · rw [u]
    have := short14a n l h
    have := Nat.mul_le_mul_right (blue n l) (show 2 ≤ 2*b by omega)
    have := Nat.mul_le_mul_left (green n l) q
    omega

end Ternary.Hazel
