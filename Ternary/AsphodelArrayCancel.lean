import Ternary.AsphodelInterlockCap

/-! Absorb the untransported diagonal. -/
namespace Ternary.AsphodelArray
open Cycle Lift
set_option maxHeartbeats 16840000
set_option maxRecDepth 16846

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelPulse AsphodelTrit AsphodelLetter AsphodelRemainderPair
open AsphodelChoice AsphodelPathsPair
variable {d : Nat} {L : List (Box d)} {z v : Window d} {i j k l : Fin d}
open AsphodelChannels
open AsphodelBucket
open AsphodelForks
open AsphodelLabels
open AsphodelDial
open AsphodelGuard
open AsphodelMatrix
open AsphodelInterlock
variable {M X P Q W t : Nat}
theorem absorb_square {u a b : Nat} (h : u≤a+b) :
    u^2≤2*u*a+b^2 := by
  by_cases s : u≤a
  · have p := Nat.mul_le_mul_left u s
    grind
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (show a≤u by omega)
  have r := Nat.pow_le_pow_left (show c≤b by omega) 2
  have eq : (a+c)^2+a^2=2*(a+c)*a+c^2 := by grind
  rw [hc]
  omega

theorem remove_population (s : 2*X^2≤M*(X+2*P))
    (p : P^2+d*X^2≤d^2*M*X) (q : X≤d*M) :
    X^3≤d^2*M^3 := by
  by_cases z : X=0
  · simp [z]
  rw [Nat.mul_add] at s
  have a := absorb_square s
  have b := Nat.mul_le_mul_left (4*M^2) p
  have c := Nat.mul_le_mul_left (4*M*X^2) q
  apply Nat.le_of_mul_le_mul_left _ (show 0<4*X by omega)
  grind

end Ternary.AsphodelArray
