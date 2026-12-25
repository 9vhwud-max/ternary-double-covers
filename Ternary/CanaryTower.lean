import Ternary.CanaryCastle

/-! The transfer from the five-dimensional gap to nine axes. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul)
theorem residual {L : List (Box 8)} (h : Double L) :
    59202≤5375*C L 0+3106*C L 1+1484*C L 2+552*C L 3+144*C L 4 := by
  have b := Hazel.base_price h
  have p := Hazel.lift_four (d:=7) (a:=209) (b:=162) (c:=84) (t:=24) (m:=2262) h
    (fun _ g => by have := cut7 g; omega)
  have u := extra8 h
  have q := (cut8 h).2
  omega

def fee8 : Quote 8 := short 5375 3106 1484 552 144 59202 (fun _ h => residual h)

def account8 (v : StrictFive) := ((fee6 v).lift.lift.scale 2).plus fee8

set_option maxHeartbeats 6000000 in
theorem gain8 (v : StrictFive) : Depth 8 313 :=
  round_down (account8 v) (15*128) 15 313 (by
    change ∀ i : Fin 9, 2*Yarrow.step 8 (Yarrow.step 7 (tariff 55 41 24 12 4)) i.val+
      tariff 5375 3106 1484 552 144 i.val + 1920*(8+i.val)≤1920*14+15*2^i.val
    decide +kernel) (by
    change 1920*312+15*(2*3^8)<2*(24*(21*731))+59202
    decide +kernel)

theorem gain9 (v : StrictFive) : Depth 9 806 := by
  intro L h
  have c : sumCuts shortage L=sumCuts (fun _ => 0) L := by
    apply integrate_eq h
    intro A ha
    have := (ticks (gain8 v) ha).2
    unfold shortage; omega
  rw [constant,Nat.mul_zero] at c
  have := burden h
  have := ticks Sandpiper.nine h
  omega

theorem reach9 (v : StrictFive) {L : List (Box 9)} (h : Double L) : 512≤L.length := by
  have := gain9 v L h
  have := sections (d:=8) (m:=273) (fun _ g => Wigeon.lower8 g) h
  omega

end Ternary.Canary
