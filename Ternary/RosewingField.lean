import Ternary.RosewingPoint

/-! The local certificate, retaining a variance penalty before cancellation. -/
namespace Ternary.Rosewing
open Lower Chart
set_option maxHeartbeats 6330000
set_option maxRecDepth 6336

open Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Hoatzin
open Skua hiding fund
open Stiltfinch Dovelet Bricktail Tricolour Batbird

variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
open Bobwhite
open Greaterwing
open Alula

variable (P : Field L J)

theorem weighted :
    P.sum (Greaterwing.combined L J)+371700*J.length^2*P.sum (degreeAt L J)+
    2*P.sum (remainderAt L J) ≤
    J.length^3*(P.sum (fun _ => fund)+176400*P.sum (halfAt L))+
      1479900*J.length^2*P.sum (Xantus.drift L J) := by
  have t := P.le (fun _ h => at_position h)
  simp only [P.add,P.mul] at t
  exact t

theorem with_remainder :
    J.length^2*(371700*P.sum (useAt L J))+4*P.sum (remainderAt L J) ≤
      J.length^2*(176400*J.length*P.sum (countAt L)+
        2959800*P.sum (Xantus.drift L J)+43845300*P.sum (countAt L)) := by
  have u : P.sum (useAt L J)=2*P.sum (degreeAt L J) := P.mul 2 (degreeAt L J)
  have w : P.sum (countAt L)=2*P.sum (halfAt L) := by
    rw [←P.mul]
    exact P.eqSum fun t h => twice h.exactCover t
  have a := Greaterwing.integral P
  rw [u,w]
  have b := weighted P
  grind

theorem linear_field :
    371700*P.sum (useAt L J) ≤ 176400*J.length*P.sum (countAt L)+
        2959800*P.sum (Xantus.drift L J)+43845300*P.sum (countAt L) := by
  by_cases e : J.length=0
  · have hj : J=[] := List.length_eq_zero_iff.mp e
    subst J
    have st : P.sum (useAt L [])=0 := by
      have he : useAt L []=(fun _ => 0) := by funext; simp [useAt,total]
      rw [he,P.zero]
    rw [st]; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<J.length^2 from Nat.pow_pos (by omega))
  exact Nat.le_trans (Nat.le_add_right _ _) (with_remainder P)

theorem line_certificate : Anhinga.Local 371700 176400 1479900 43845300 := by
  intro n W I Q
  exact linear_field Q

end Ternary.Rosewing
