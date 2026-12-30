import Ternary.RosewingLane

/-! The three-axis inequality with its line remainders. -/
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

theorem at_position (h : Cell L J v) :
    combined L J v+371700*J.length^2*degreeAt L J v+2*remainderAt L J v ≤
    J.length^3*(fund+176400*halfAt L v)+1479900*J.length^2*Xantus.drift L J v := by
  have a := total_le J _ _ fun i _ => total_le J _ _ fun j _ => averaged h i j
  have b := pool L v J
  simp only [total_plus,total_const,total_scale] at a b
  unfold Greaterwing.combined tripleTotal
  unfold tripleTotal at b
  grind

end Ternary.Rosewing
