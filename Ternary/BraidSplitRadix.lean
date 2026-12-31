import Ternary.BraidCoverCertificate

/-! Uniqueness of one nonnegative radix step and its power bound. -/
namespace Ternary.BraidSplit
open Cycle Lift
set_option maxHeartbeats 9740000
set_option maxRecDepth 9746

open ForkBoard (Floor tensor)
open ForkSeat (Seat)
open GrovePath (Entry Sound Move)
open GroveStage (Short Aligned)
open GroveBulk (Portal)
open BraidLine (attach)
open BraidSites (Small combine)
open BraidPly (Family more expand)
open BraidHold (tree)
variable {k F A N h i j t d a b u v w : Nat} {X Y : Family}
open BraidDeep (Meter goes Rise Decoder Sync)
variable {S : Meter X} {T : Meter Y} {x y z : X.board.Key}
open BraidCover (Cert Limits)
theorem split {t' u' : Nat} (p : t<F) (q : t'<F) (e : t+F*u=t'+F*u') :
    t=t' ∧ u=u' := by
  have g := congrArg (· % F) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt q] at g
  subst t'
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega : 0<F) (Nat.add_left_cancel e)⟩

theorem power (l : t<F) (m : u<F^h) : t+F*u<F^(h+1) := by
  have z := Nat.mul_le_mul_left F (Nat.succ_le_of_lt m)
  rw [Nat.mul_succ] at z
  rw [Nat.pow_succ,Nat.mul_comm (F^h)]
  omega

theorem small (l : t<F) (m : t+F*u<F) : u=0 := by
  have _ : 0<F := Nat.lt_of_le_of_lt (Nat.zero_le _) l
  by_cases e : u=0
  · exact e
  have z := Nat.mul_le_mul_left F (show 1≤u by omega)
  rw [Nat.mul_one] at z
  omega

end Ternary.BraidSplit
