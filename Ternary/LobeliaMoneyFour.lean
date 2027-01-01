import Ternary.LobeliaMoneyLight

/-! The disjoint rates use only one diameter budget. -/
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
theorem four_marks (h : Cell L J v) (i j : Fin d) :
    darkPay L v i j*(4*total J (Xantus.balanced L v)+3*degreeAt L J v) ≤
    3*darkPay L v i j*J.length+942132*Xantus.drift L J v := by
  by_cases hp : halfAt L v=2
  · have a := Xantus.reserve h (by rw [twice h.exactCover,hp])
    have := degree_sum L J v
    have c := Nat.mul_le_mul_left (darkPay L v i j)
      (show 4*total J (Xantus.balanced L v)+3*degreeAt L J v ≤
        3*J.length+3*Xantus.drift L J v by omega)
    have f : darkPay L v i j≤314044 := next_cap ..
    have := Nat.mul_le_mul_right (3*Xantus.drift L J v) f
    grind
  simp [darkPay,nextRate,hp]

theorem either_rate (h : Cell L J v) (i j : Fin d) :
    2*lightPay L v i j*degreeAt L J v+
     darkPay L v i j*(4*total J (Xantus.balanced L v)+3*degreeAt L J v) ≤
      (lightPay L v i j+3*darkPay L v i j)*J.length+942132*Xantus.drift L J v := by
  by_cases hp : halfAt L v=1
  · have t : darkPay L v i j=0 := by simp [darkPay,nextRate,hp]
    rw [t,Nat.zero_mul,Nat.add_zero,Nat.mul_zero,Nat.add_zero]
    have := two_marks h i j
    omega
  have t : lightPay L v i j=0 := by simp [lightPay,firstRate,hp]
  simpa only [t,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.mul_assoc] using
    four_marks h i j

end Ternary.LobeliaMoney
