import Ternary.LobeliaCylinderAt

/-! A field inequality retaining the squares. -/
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

theorem weighted :
    P.sum (LobeliaVariance.combined L J)+271966*J.length^2*P.sum (degreeAt L J)+
    2*P.sum (remainderAt L J) ≤
    J.length^3*(P.sum (fun _ => fund)+127984*P.sum (halfAt L))+
      942132*J.length^2*P.sum (Xantus.drift L J) := by
  have t := P.le (fun _ h => at_position h)
  simp only [P.add,P.mul] at t
  exact t

theorem with_remainder :
    J.length^2*(271966*P.sum (useAt L J))+4*P.sum (remainderAt L J) ≤
      J.length^2*(127984*J.length*P.sum (countAt L)+
        1884264*P.sum (Xantus.drift L J)+3783246*P.sum (countAt L)) := by
  have u : P.sum (useAt L J)=2*P.sum (degreeAt L J) := P.mul 2 (degreeAt L J)
  have w : P.sum (countAt L)=2*P.sum (halfAt L) := by
    rw [←P.mul]
    exact P.eqSum fun t h => twice h.exactCover t
  have a := LobeliaVariance.integral P
  rw [u,w]
  have b := weighted P
  grind

end Ternary.LobeliaComplete
