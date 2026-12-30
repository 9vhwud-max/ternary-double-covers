import Ternary.RosewingWeights

/-! Average first over the distinguished direction. -/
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

theorem exact_credit (h : Cell L J v) (i j : Fin d) (hk : k∈J) :
    payAt L v i j k+371700*live L v k+
      (lightPay L v i j+3*darkPay L v i j+sunk L v i j+sunk L v j i)=
    fund+176400*halfAt L v+2*lightPay L v i j*live L v k+
      darkPay L v i j*(4*Xantus.balanced L v k+3*live L v k)+benefit L v i j k := by
  have t := unshift (halfAt L v) (Dunnock.mass L v i j) (loadAt L v j) (loadAt L v i)
    (blanks L v i j) (loadAt L v k%2) (Xantus.balanced L v k) (by omega)
  rw [h.parity hk]
  unfold lightPay darkPay sunk payAt benefit
  rw [mass_swap L v j i]
  omega

theorem averaged (h : Cell L J v) (i j : Fin d) :
    total J (payAt L v i j)+371700*degreeAt L J v+
      J.length*(sunk L v i j+sunk L v j i) ≤
    (fund+176400*halfAt L v)*J.length+1479900*Xantus.drift L J v+
      total J (benefit L v i j) := by
  have a := equal_on J fun _ hk => exact_credit h i j hk
  simp only [total_plus,total_const,total_scale] at a
  have b := either_rate h i j
  unfold degreeAt at b ⊢
  grind

end Ternary.Rosewing
