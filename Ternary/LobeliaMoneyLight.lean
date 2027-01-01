import Ternary.LobeliaRebatePool

/-! Four-dimensional co-occurrences are not assumed in the two-mark price. -/
namespace Ternary.LobeliaMoney
open Cycle Lift
set_option maxHeartbeats 17110000
set_option maxRecDepth 17116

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
def lightPay (L : List (Box d)) (v : Window d) (i j : Fin d) :=
  firstRate (halfAt L v) (Dunnock.mass L v i j) (loadAt L v j) (loadAt L v i)
    (blanks L v i j)

def darkPay (L : List (Box d)) (v : Window d) (i j : Fin d) :=
  nextRate (halfAt L v) (Dunnock.mass L v i j) (loadAt L v j) (loadAt L v i)
    (blanks L v i j)

theorem two_marks (h : Cell L J v) (i j : Fin d) :
    2*lightPay L v i j*degreeAt L J v ≤
      lightPay L v i j*J.length+372828*Xantus.drift L J v := by
  by_cases hp : halfAt L v=1
  · have a := Xantus.light h (by rw [twice h.exactCover,hp])
    have b : 2*degreeAt L J v ≤ J.length+Xantus.drift L J v := by
      unfold Xantus.drift
      omega
    have c := Nat.mul_le_mul_left (lightPay L v i j) b
    have f : lightPay L v i j≤372828 := first_cap ..
    have := Nat.mul_le_mul_right (Xantus.drift L J v) f
    grind
  simp [lightPay, firstRate, hp]

end Ternary.LobeliaMoney
