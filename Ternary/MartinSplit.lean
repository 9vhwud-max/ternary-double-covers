import Ternary.MartinRoof

/-! The central credit is paid by the spare d minus ten units. -/
namespace Ternary.Martin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail


open Magpie
theorem blank_bound {R G H U B Y : Nat} (a : H≤G+R)
    (h : 1≤H) (l : U+Y≤1) (w : Y≤B) :
    4*H+U*B+Y+2*(if 0<R then 1 else 0) ≤
      4+4*R+B*H+2*G*(H-1) := by
  have g : U*B+Y≤B*H := by
    have := Nat.mul_le_mul_left B h
    by_cases z : U=0
    · rw [z,Nat.zero_mul]; omega
    rw [show U=1 by omega,Nat.one_mul]; omega
  by_cases e : 2≤G
  · have := Nat.mul_le_mul_right (H-1) (show 4≤2*G by omega)
    split <;> omega
  by_cases f : G=1
  · rw [f,show 2*1=2 by decide]
    split <;> omega
  split <;> omega

theorem centre_balance {U B D : Nat} (h : U+B≤9+D) :
    U*B+2*(if 0<U+B then 1 else 0) ≤ (2+D)*(U+B)+B := by
  by_cases a : U≤2
  · have := Nat.mul_le_mul_right B a
    have := Nat.mul_le_mul_right (U+B) (show 2≤2+D by omega)
    by_cases z : U=0
    · subst U; simp only [Nat.zero_mul]; split <;> omega
    split <;> omega
  have q : 10*U≤U*U+25 := by
    by_cases m : U≤5
    · have y : U+(5-U)=5 := by omega
      have z₁ : (U+(5-U))*(U+(5-U))=25 := by rw [y]
      have z₂ : 10*U=2*(U+(5-U))*U := by rw [y]
      have z₃ : 10*U+(5-U)*(5-U)=U*U+25 := by rw [z₂,←z₁]; grind
      omega
    have y : 5+(U-5)=U := by omega
    have z : 10*U+(U-5)*(U-5)=U*U+25 := by
      calc
        _ = 10*(5+(U-5))+(U-5)*(U-5) := by rw [y]
        _ = (5+(U-5))*(5+(U-5))+25 := by grind
        _ = _ := by rw [y]
    omega
  have k := Nat.mul_le_mul_left (U-3) h
  have l : U-3+3=U := by omega
  have e₁ : (U-3)*(U+B)+3*(U+B)=U*(U+B) := by rw [←Nat.add_mul,l]
  have e₂ : (U-3)*(9+D)+3*(9+D)=U*(9+D) := by rw [←Nat.add_mul,l]
  have : (2+D)*(U+B) = 2*(U+B)+U*D+D*B := by grind
  rw [Nat.mul_add U U B] at e₁
  rw [Nat.mul_add U 9 D,Nat.mul_comm U 9] at e₂
  split <;> omega

theorem centre_bound {G R H : Nat} (a : H≤G+R) :
    2*H + 2*(if 0<R then 1 else 0) ≤ 2+2*G*(H-1)+4*R := by
  by_cases e : G=0
  · split <;> omega
  have := Nat.mul_le_mul_right (H-1) (show 2≤2*G by omega)
  split <;> omega

end Ternary.Martin
