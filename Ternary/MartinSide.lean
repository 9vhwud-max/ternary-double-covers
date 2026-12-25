import Ternary.MartinInner

/-! One neighbour pays the full two-edge cost in the absence of units. -/
namespace Ternary.Martin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis hiding degree
variable {f : Fin d → Fin d}

open Wagtail


open Magpie
theorem spare (g : ∀ i, Xij L s i=0) (e : i≠s) :
    degree L heavy i+2≤d := by
  have k (j) : heavy (Xij L i j)+base i j+base s j ≤ 1 := by
    by_cases a : j=i
    · subst j; simp [Xij,base,heavy,e]
    by_cases b : j=s
    · subst j; simp [Xij_symm L i s,g,base,heavy,e.symm]
    simp [base,a,b,heavy]; split <;> decide
  have x := sumI_mono k
  rw [sumI_add,sumI_add,base_sum,base_sum,p_one,Nat.one_mul] at x
  exact x

theorem inner_balance {R G H : Nat} (hd : 10≤d)
    (a : H≤G+R) (h : 1≤H) (l : H+2≤d) :
    8*H≤8+(d-3)*R+4*G*(H-1) := by
  have t := Nat.mul_le_mul_right R (show 7≤d-3 by omega)
  by_cases m : 2≤G
  · have := Nat.mul_le_mul_right (H-1) (show 8≤4*G by omega)
    omega
  by_cases n : G=1
  · rw [n,show 4*1=4 by decide]; omega
  by_cases u : d=10
  · omega
  have := Nat.mul_le_mul_right R (show 8≤d-3 by omega)
  omega

theorem inner_charges (hd : 10≤d) (H : Hub L s o) (F : Routing L s f)
    (g : ∀ i, Xij L s i=0) :
    8*mass L heavy+8+mass L two≤
      8*d+(d-3)*mass L red+2*sumT (due L) := by
  have u (i) : 8*degree L heavy i+8*base s i+degree L two i ≤
      8+(d-3)*degree L red i+2*slice (due L) i := by
    by_cases e : i=s
    · subst i; simp [degree,g,base,heavy,two,red,sumI_zero]
    have l := lines H F i
    rw [base,ite_eq_right e] at l ⊢
    have z : 1≤degree L heavy i := by omega
    have t := inner_balance hd (red_cap L i).1 z (spare g e)
    have x := treatment L i
    have := Nat.mul_le_mul_left (degree L two i) z
    rw [Nat.mul_assoc 4] at t
    rw [Nat.mul_assoc 2 (degree L Magpie.four i)] at x
    omega
  have w := sumI_mono u
  simp only [sumI_add,sumI_mul,p_one,base_sum,Nat.mul_one] at w
  exact w

end Ternary.Martin
