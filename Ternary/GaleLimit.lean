import Ternary.GaleUniform
import Ternary.GaleVolume
import Ternary.GaleTieHigh

/-! A finite bound with an exponentially small volume term. -/
namespace Ternary.Gale
open Lower Chart DawnMix EmberPattern FlarePick GaleTie
set_option maxHeartbeats 3000000
variable {d : Nat} {A M : List (Box (d+3))}

theorem clipped (lo : Floor (d+2)) (h : Mixed A M) (p : Pairs A) (y : Nat) :
    954*y*d*2^d ≤ 120*y*d*(A.length+M.length) + (2445*d+39*y*y)*2^d +
      24*y*d*(rare A+rare M) := by
  by_cases u : A.length+M.length ≤ 8*2^d
  · have a := Nat.mul_le_mul_left (60*y) (faceBound lo h)
    have b := Nat.mul_le_mul_left (2*y*d) (room lo h p)
    have c := Nat.mul_le_mul_left (3*(100*d+y*y)*2^d) u
    have e := centeredSharp h p y
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
    rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at a b e
    grind
  have := Nat.mul_le_mul_left (120*y*d) (show 8*2^d ≤ A.length+M.length by omega)
  grind

theorem envelope (lo : Floor (d+2)) (h : Mixed A M) (p : Pairs A) (y : Nat) :
    256^(d/5)*(954*y*d*2^d) ≤
      256^(d/5)*(120*y*d*(A.length+M.length) + (2445*d+39*y*y)*2^d) +
        1104*y*d*243^(d/5)*2^d := by
  have := Nat.mul_le_mul_left (256^(d/5)) (clipped lo h p y)
  have := Nat.mul_le_mul_left (24*y*d) (volumeBound h)
  grind

theorem rareBound (h : Mixed A M) (big : 1000 ≤ d) :
    48*(rare A + rare M) ≤ 2^d := by
  have e (k : Nat) (u : 200 ≤ k) : 48*46*243^k ≤ 256^k := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le u
    rw [Nat.pow_add,Nat.pow_add]
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide +kernel) (Nat.pow_le_pow_left (by decide) _)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 256^(d/5) by exact Nat.pow_pos (by decide))
  have := Nat.mul_le_mul_left 48 (volumeBound h)
  have := Nat.mul_le_mul_right (2^d) (e (d/5) (by omega))
  grind

theorem ninetyNine (lo : Floor (d+2)) (h : Mixed A M) (p : Pairs A)
    (big : 40000 ≤ d) : 99*2^(d+3) ≤ 100*(A.length+M.length) := by
  have a := clipped lo h p 1600
  have b := Nat.mul_le_mul_left (800*d) (rareBound h (by omega))
  have e := Nat.mul_le_mul_right (2^d) big
  rw [Nat.pow_add]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 1920*d by omega)
  grind

end Ternary.Gale
