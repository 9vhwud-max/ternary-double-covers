import Ternary.LobeliaCompleteFull

/-! A new clean-field certificate with exact integer constants. -/
namespace Ternary.LobeliaComplete
open Cycle Lift
set_option maxHeartbeats 17130000
set_option maxRecDepth 17136

open Lower Chart Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Hoatzin
open Skua hiding fund
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile LobeliaRates LobeliaBid LobeliaPaired LobeliaCost LobeliaAccept
open Bobwhite (blanks)
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
open LobeliaBoundaries
open LobeliaPosition
open LobeliaVariance
open Alula (mass_swap)
open LobeliaRebate
open LobeliaMoney
open LobeliaCylinder
variable (P : Field L J)

theorem linear_field :
    271966*P.sum (useAt L J) ≤ 127984*J.length*P.sum (countAt L)+
        1884264*P.sum (Xantus.drift L J)+3783246*P.sum (countAt L) := by
  by_cases e : J.length=0
  · have hj : J=[] := List.length_eq_zero_iff.mp e
    subst J
    have st : P.sum (useAt L [])=0 := by
      have he : useAt L []=(fun _ => 0) := by funext; simp [useAt,total]
      rw [he,P.zero]
    rw [st]; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<J.length^2 from Nat.pow_pos (by omega))
  exact Nat.le_trans (Nat.le_add_right _ _) (with_remainder P)

theorem line_certificate : Anhinga.Local 271966 127984 942132 3783246 := by
  intro n W I Q
  exact linear_field Q

end Ternary.LobeliaComplete
