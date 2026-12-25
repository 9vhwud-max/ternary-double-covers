import Ternary.EgretMixed

/-! An integer improvement in dimension eight and the second-moment lift to nine. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

def balance8 : Quote 8 := short 3449 1410 424 96 0 14430 (by
  intro B h
  have := Hazel.base_price h
  have := extra8 h
  have := (cut8 h).1
  omega)

def pot8 := ((sigma.lift.scale 2).plus P.lift.lift).plus (balance8.scale 4)

set_option maxHeartbeats 8000000 in
theorem eight : Depth 8 316 :=
  round_down pot8 (60*128) 60 316 (by decide +kernel) (by decide +kernel)

theorem narrow8 {L : List (Box 8)} (h : Double L) (s : L.length≤273) :
    3504≤W L ∧ W L≤3506 := by
  have := sections (d:=7) (m:=146) (fun _ g => Wigeon.lower7 g) h
  have := eight L h
  omega

theorem nine : Depth 9 812 := by
  intro L h
  have g : 3*9*316 ≤ Hazel.sumCuts dep L :=
    Hazel.cut_ge h (fun _ f => (ticks eight f).2)
  have := variance h
  have := moment_floor h
  have := ticks Sandpiper.nine h
  omega

theorem narrow9 {L : List (Box 9)} (h : Double L) (s : L.length≤512) :
    7371≤W L ∧ W L≤7380 := by
  have := sections (d:=8) (m:=273) (fun _ g => Wigeon.lower8 g) h
  have := nine L h
  omega

end Ternary.Egret
