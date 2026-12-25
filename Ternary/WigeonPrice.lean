import Ternary.WigeonSix

/-! Use parity and the matched case at the low corner of the seven-dimensional price. -/
namespace Ternary.Wigeon
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
variable {L : List (Box 7)}

theorem near (h : Double L) :
    2268≤126*C L 0+120*C L 1+86*C L 2+36*C L 3 := by
  have t := Hazel.lift_four (d:=6) (a:=18) (b:=14) (c:=6) (t:=0) (m:=108) h
    (fun B g => by have := Avocet.even_price (by decide) (by decide) g; omega)
  omega

theorem seven_price (h : Double L) :
    6890≤1047*C L 0+558*C L 1+244*C L 2+72*C L 3 := by
  have p := near h
  have g := Hazel.base_price h
  have u := Hazel.pair_price (by decide) h
  have v := Hazel.mod32 h
  by_cases a : C L 0=0
  · have r : C L 1=3 ∨ C L 1=5 ∨ C L 1=7 ∨ 9≤C L 1 := by omega
    rcases r with b|b|b|b
    · have l := Nuthatch.small (by decide) h a b
      have q : C L 2=12 ∨ C L 2=14 ∨ 16≤C L 2 := by omega
      rcases q with c|c|c
      · have := Ibis.seven h a b c; omega
      · omega
      · omega
    · have := Myrtle.blank_half h a
      have := Myrtle.partition L
      have := Hazel.sparse h (m:=2) (by decide) (by omega)
      omega
    · have := Avocet.seven (by decide) h a b; omega
    · omega
  omega

end Ternary.Wigeon
