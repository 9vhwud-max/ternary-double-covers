import Ternary.LobeliaRebateOne

/-! Simultaneous cancellation with all repeated axes retained. -/
namespace Ternary.LobeliaRebate
open Cycle Lift
set_option maxHeartbeats 17100000
set_option maxRecDepth 17106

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
def sunk (L : List (Box d)) (v : Window d) (i j : Fin d) :=
  reserve (loadAt L v i) (Dunnock.mass L v i j) (loadAt L v j)

def benefit (L : List (Box d)) (v : Window d) (i j k : Fin d) :=
  LobeliaProfile.spread (loadAt L v k) (Dunnock.mass L v k i) (loadAt L v i)
    (Dunnock.mass L v k j) (loadAt L v j)

def remainderAt (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  total J (fun k => residue J (loadAt L v k) (Dunnock.mass L v k) (loadAt L v))

theorem pool (L : List (Box d)) (v : Window d) (J : List (Fin d)) :
    tripleTotal J (benefit L v) + 2*remainderAt L J v =
    J.length * total J (fun i => total J (fun j =>
      sunk L v i j+sunk L v j i)) := by
  have e := equal_on J fun k _ =>
    balance_line J (loadAt L v k) (Dunnock.mass L v k) (loadAt L v)
  rw [rotate_total]
  simp only [total_plus,total_scale] at e ⊢
  have t := transpose J J (sunk L v)
  unfold tripleTotal benefit remainderAt sunk
  unfold sunk at t
  grind

end Ternary.LobeliaRebate
