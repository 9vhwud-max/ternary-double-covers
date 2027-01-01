import Ternary.LobeliaParitySum

/-! Compare two extensions using both transverse line sums. -/
namespace Ternary.LobeliaCost
open Cycle Lift
set_option maxHeartbeats 16940000
set_option maxRecDepth 16946

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile
open LobeliaRates
open LobeliaBid
open LobeliaPaired
open LobeliaCells
open LobeliaFloors
open LobeliaParity
/-- The other two pages are written with the distinguished axis first. -/
def throughY (F : Map3) (y : Ink) : Map2 := fun z x => F x y z

def throughX (F : Map3) (x : Ink) : Map2 := fun z y => F x y z

def offer (F : Map3) (x y z : Ink) :=
  let P := pageZ F z
  slot (mass2 P) P (shade2 (depth F)) (balance F z) x y +
    spread (depth F x y) (mass2 (throughY F y))
      (vert P y) (mass2 (throughX F x)) (horiz P x)

def sideSum (F : Map3) := volume3 (offer F)
def allSum (F : Map3) := sideSum F+sideSum (turn F)+sideSum (turn (turn F))

end Ternary.LobeliaCost
