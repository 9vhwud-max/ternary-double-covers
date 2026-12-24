import Ternary.PipitNine

/-! The affine-leaf surcharge is additive for all completions, not just those constructed along a tree. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

variable {q : Nat}

theorem paid (r : Tree I L q) (d : I.Nodup) : Paid I L q := by
  induction r with
  | point | triangle | cycle => intro M h;simp
  | affine e => exact affine_paid e d
  | idle hi c r ih => exact Paid.idle d (by have := r.sound;omega) hi c (ih (d.erase _))
  | glue e _ _ l u =>
    have v := e.nodup d
    exact Paid.glue e d (l v.1) (u v.2.1)

theorem lower (r : Tree I L q) (d : I.Nodup) (h : Fits I L M) :
    2^I.length + 1 + q ≤ L.length + M.length := by
  have a := paid r d M h
  have e := h.account d (by have := r.sound;omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos I.length)
  rw [Nat.mul_add,Nat.mul_comm _ q]
  omega

end Ternary.Pipit
