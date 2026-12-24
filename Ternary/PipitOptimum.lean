import Ternary.PipitFamily

/-! Sharp coupling between the odd-window price and the minimum number of masks. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Elm CometCore DawnMix

theorem fronts (s t : Nat) : Front s t := by
  have zero (s : Nat) : Front s 0 := by
    induction s with
    | zero => exact Front.point
    | succ s ih => exact ih.add Front.five
  induction t with
  | zero => exact zero s
  | succ t ih => exact ih.add Front.nine

theorem optimum (s t : Nat) :
    ∃ G C : List (Box (5*s+4*t)), Pure G ∧ Mixed G C ∧ G.length = 8*s+7*t+2 ∧
      G.length+C.length = 2^(5*s+4*t)+1+t ∧
      (∀ N, Mixed G N → C.length ≤ N.length) ∧
      Tree (axes (5*s+4*t)) (G.map omitted) t ∧
      16*CometCore.bill G = (139*s+128*t+16)*2^(5*s+4*t) := by
  obtain ⟨G,C,p,h,m,n,y⟩ := fronts s t
  have v : Twice G := fun i => by have := h i;omega
  obtain ⟨q,r,_,_,l,_,w⟩ := exact_price p v (by omega)
  have e := l C h
  have u : 51*t ≤ 51*q := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (5*s+4*t))
    rw [m] at w
    grind
  rw [show q=t by omega] at r l
  exact ⟨G,C,p,h,m,n,fun N z => by have := l N z;omega,r,y⟩

theorem coupled {d : Nat} {G C : List (Box d)} (p : Pure G) (h : Mixed G C)
    (ne : 0 < G.length) :
    128*CometCore.bill G + (201+51*2^d)*2^d ≤ (190*G.length+51*C.length)*2^d := by
  have v : Twice G := fun i => by have := h i;omega
  obtain ⟨_,_,_,_,l,_,w⟩ := exact_price p v ne
  have u := Nat.mul_le_mul_right (2^d) (l C h)
  grind

end Ternary.Pipit
