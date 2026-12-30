import Ternary.AlulaPool

/-! Two disjoint filters use one common diameter budget. -/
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

def lightPay (L : List (Box d)) (v : Window d) (i j : Fin d) :=
  firstRate (halfAt L v) (Dunnock.mass L v i j) (loadAt L v j) (loadAt L v i)
    (blanks L v i j)

def darkPay (L : List (Box d)) (v : Window d) (i j : Fin d) :=
  nextRate (halfAt L v) (Dunnock.mass L v i j) (loadAt L v j) (loadAt L v i)
    (blanks L v i j)

theorem two_marks (h : Cell L J v) (i j : Fin d) :
    2*lightPay L v i j*degreeAt L J v ≤
      lightPay L v i j*J.length+424528*Xantus.drift L J v := by
  by_cases hp : halfAt L v=1
  · have a := Xantus.light h (by rw [twice h.exactCover,hp])
    have b : 2*degreeAt L J v ≤ J.length+Xantus.drift L J v := by
      unfold Xantus.drift
      omega
    have c := Nat.mul_le_mul_left (lightPay L v i j) b
    have f : lightPay L v i j≤424528 := first_cap ..
    have := Nat.mul_le_mul_right (Xantus.drift L J v) f
    grind
  simp [lightPay, firstRate, hp]

theorem four_marks (h : Cell L J v) (i j : Fin d) :
    darkPay L v i j*(4*total J (Xantus.balanced L v)+3*degreeAt L J v) ≤
    3*darkPay L v i j*J.length+1479900*Xantus.drift L J v := by
  by_cases hp : halfAt L v=2
  · have a := Xantus.reserve h (by rw [twice h.exactCover,hp])
    have := degree_sum L J v
    have c := Nat.mul_le_mul_left (darkPay L v i j)
      (show 4*total J (Xantus.balanced L v)+3*degreeAt L J v ≤
        3*J.length+3*Xantus.drift L J v by omega)
    have f : darkPay L v i j≤493300 := next_cap ..
    have := Nat.mul_le_mul_right (3*Xantus.drift L J v) f
    grind
  simp [darkPay,nextRate,hp]

theorem either_rate (h : Cell L J v) (i j : Fin d) :
    2*lightPay L v i j*degreeAt L J v+
     darkPay L v i j*(4*total J (Xantus.balanced L v)+3*degreeAt L J v) ≤
      (lightPay L v i j+3*darkPay L v i j)*J.length+1479900*Xantus.drift L J v := by
  by_cases hp : halfAt L v=1
  · have t : darkPay L v i j=0 := by simp [darkPay,nextRate,hp]
    rw [t,Nat.zero_mul,Nat.add_zero,Nat.mul_zero,Nat.add_zero]
    have := two_marks h i j
    omega
  have t : lightPay L v i j=0 := by simp [lightPay,firstRate,hp]
  simpa only [t,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.mul_assoc] using
    four_marks h i j

end Ternary.Rosewing
