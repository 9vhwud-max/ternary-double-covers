import Ternary.EuphoniaSquare

/-! A new unrestricted local certificate with an explicit stability term. -/
namespace Ternary.Euphonia
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Skua Hoatzin

variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
variable (P : Field L J)

theorem weighted_point :
    P.sum (prices L J)+311450*J.length^2*P.sum (degreeAt L J)+P.sum (penalty L J) ≤
    J.length^3*(P.sum (fun _ => base)+149496*P.sum (halfAt L))+
      776820*J.length^2*P.sum (Xantus.drift L J) := by
  have t := P.le (fun _ h => point h)
  simp only [P.add,P.mul] at t
  exact t

theorem field_penalty :
    J.length^2*(311450*P.sum (useAt L J))+2*P.sum (penalty L J) ≤
      J.length^2*(149477*J.length*P.sum (countAt L)+
        1553640*P.sum (Xantus.drift L J)+1545378*P.sum (countAt L)) := by
  have x : P.sum (asking L)=P.sum (fun _ => base)+19*P.sum (halfAt L) := by
    unfold asking
    rw [P.add,P.mul]
  have u : P.sum (useAt L J)=2*P.sum (degreeAt L J) := P.mul 2 (degreeAt L J)
  have v : P.sum (countAt L)=2*P.sum (halfAt L) := by
    rw [←P.mul]
    exact P.eqSum fun w h => twice h.exactCover w
  have a := Dunnock.aggregate P
  rw [x] at a
  rw [u,v]
  have b := weighted_point P
  grind

/-- A uniform certificate without penalties or divisibility conditions. -/
theorem field :
    311450*P.sum (useAt L J) ≤ 149477*J.length*P.sum (countAt L)+
        1553640*P.sum (Xantus.drift L J)+1545378*P.sum (countAt L) := by
  by_cases e : J.length=0
  · have hj : J=[] := List.length_eq_zero_iff.mp e
    subst J
    have st : P.sum (useAt L [])=0 := by
      have he : useAt L []=(fun _ => 0) := by funext; simp [useAt,total]
      rw [he,P.zero]
    rw [st]; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<J.length^2 from Nat.pow_pos (by omega))
  exact Nat.le_trans (Nat.le_add_right _ _) (field_penalty P)

theorem certificate : Anhinga.Local 311450 149477 776820 1545378 := by
  intro n W I Q
  exact field Q

end Ternary.Euphonia
