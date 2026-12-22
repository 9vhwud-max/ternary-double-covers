import Ternary.KiteCore

/-! At most one projected singleton class can receive the large-class
allowance on a nonchanging axis. -/
namespace Ternary.MintQuiet
open Lower Chart DawnMix CometCore HaloAxis KiteCore
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+1))}

theorem changes (h : Mixed A M) (bad : A.length+M.length < 2^(d+1))
    (small : A.length ≤ 14) (lo : KiteCore.Local A M)
    (bound : ∀ B : List (Box d), CometCore.Twice B → B.length ≤ 14 →
      8*CometCore.weight B ≤ 2^d * (8*B.length + (if 9 ≤ B.length then 15 else 0)))
    (i : Fin (d+1)) : KiteCore.Changes A i := by
  apply Classical.byContradiction;intro quiet
  have s := countCap A i
  have t := demand h quiet (room h i lo bad)
  have e (v : Fin 3) : 8*CometCore.weight (bucket A i (.one v)) ≤
      2^d * (8*amount A i v + (if 9 ≤ amount A i v then 15 else 0)) := by
    apply bound _ (classTwice (EmberLift.twice h) quiet _)
    change amount A i v ≤ 14
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> unfold sum3 at s <;> omega
  have x := e 0;have y := e 1;have z := e 2
  have := Nat.two_pow_pos d
  simp only [sum3,Nat.mul_add,Nat.mul_left_comm (2^d) 8] at s t x y z
  split at x <;> split at y <;> split at z <;> omega

end Ternary.MintQuiet
