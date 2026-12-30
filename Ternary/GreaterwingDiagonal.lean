import Ternary.BobwhiteWindow

/-! A mass bound for repeats, including the two-axis reach of a vacant point. -/
namespace Ternary.Greaterwing
open Lower Chart
set_option maxHeartbeats 6310000
set_option maxRecDepth 6316

open Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Hoatzin
open Skua hiding fund
open Stiltfinch Dovelet Bricktail Tricolour Batbird

variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
open Bobwhite

theorem diagonal_budget (L : List (Box d)) (v : Window d) (i j k : Fin d) :
    fund ≤ payAt L v i j k+3000000*Dunnock.mass L v i j+371700*loadAt L v k := by
  by_cases h : Dunnock.mass L v i j=0
  · have t := unshift (halfAt L v) 0 (loadAt L v j) (loadAt L v i)
      (blanks L v i j) (loadAt L v k%2) (Xantus.balanced L v k) (by omega)
    have f (p x y e : Nat) : firstRate p 0 x y e=0 := by simp [firstRate,pale]
    have g (p x y e : Nat) : nextRate p 0 x y e=0 := by simp [nextRate,dark]
    simp only [f,g,reserve_out _ 0 (.inl rfl),Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at t
    rw [payAt,h]
    omega
  unfold fund; omega

variable (P : Field L J)

theorem summed_mass (hi : i∈J) (hj : j∈J) :
    2*P.sum (fun w => Dunnock.mass L w i j) ≤ 9*P.sum (halfAt L) := by
  have ht : P.sum (fun w => 2*Dunnock.mass L w i j) ≤
      P.sum (lineSum i (fun w => loadAt L w j)) := by
    apply P.le
    intro w _
    unfold Dunnock.mass
    omega
  simp only [P.mul,loadAt,P.shift i hi,P.shift j hj] at ht
  omega

theorem one_bill (hi : i∈J) (hj : j∈J) (hk : k∈J) :
    P.sum (fun _ => fund) ≤ P.sum (fun w => payAt L w i j k)+14615100*P.sum (halfAt L) := by
  have e := P.le (fun w _ => diagonal_budget L w i j k)
  simp only [P.add,P.mul,loadAt,P.shift k hk] at e
  have := summed_mass P hi hj
  omega

end Ternary.Greaterwing
