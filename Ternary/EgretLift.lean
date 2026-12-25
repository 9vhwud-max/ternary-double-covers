import Ternary.EgretPrice

/-! A new depth and a ceiling of seven units above the section floors. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
variable {A : List (Box 6)} {z : Nat}

def high : Quote 6 := short 298 233 144 77 28 4551 (fun _ h => charge h)

def balance : Quote 7 := short 1479 1054 252 72 0 8490 (by
  intro L h
  have := cut7 h
  have := Hazel.base_price h
  omega)

def full : Quote 7 := (high.lift.scale 4).plus balance

theorem seven : Depth 7 107 :=
  round_down full 2240 35 107 (by decide +kernel) (by decide +kernel)

theorem narrow {L : List (Box 7)} (h : Double L) (s : L.length≤146) :
    1638≤W L ∧ W L≤1645 := by
  have := sections (d:=6) (m:=78) (fun _ g => Umber.lower6 g) h
  have := seven L h
  omega

end Ternary.Egret
