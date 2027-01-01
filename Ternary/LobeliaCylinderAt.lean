import Ternary.LobeliaCylinderLane

/-! Keep the positive remainder before summing over the grid. -/
namespace Ternary.LobeliaCylinder
open Cycle Lift
set_option maxHeartbeats 17120000
set_option maxRecDepth 17126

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
theorem at_position (h : Cell L J v) :
    combined L J v+271966*J.length^2*degreeAt L J v+2*remainderAt L J v ≤
    J.length^3*(fund+127984*halfAt L v)+942132*J.length^2*Xantus.drift L J v := by
  have a := total_le J _ _ fun i _ => total_le J _ _ fun j _ => averaged h i j
  have b := pool L v J
  simp only [total_plus,total_const,total_scale] at a b
  unfold LobeliaVariance.combined tripleTotal
  unfold tripleTotal at b
  grind

end Ternary.LobeliaCylinder
