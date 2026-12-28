import Ternary.WattlebirdExclude

/-! Odd total count and simultaneous lower bounds on two distinct edges. -/
namespace Ternary.Bushlark
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis Wattlebird

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

theorem odd_support (L : List (Box d)) (c : C L 2 % 2=1) :
    ∃ i j, i≠j ∧ Xij L i j % 2=1 := by
  apply Classical.byContradiction; intro h
  let g := fun i j => Xij L i j / 2
  have m (i j) : Xij L i j = 2*g i j := by
    by_cases e : i=j
    · simp [g,e,Xij]
    have q : Xij L i j%2≠1 := fun x => h ⟨i,j,e,x⟩
    unfold g; omega
  have w : plane g%2=0 := even_degree g (by intro i j; unfold g; rw [Xij_symm L i])
    (by intro i; simp [g,Xij])
  have u : plane (Xij L)=2*C L 2 := sum_Xij L
  rw [funext fun i => funext (m i),plane_mul] at u
  omega

def tick (i j : Fin d) (x y : Fin d) :=
  (if x=i then 1 else 0) * (if y=j then 1 else 0)

theorem tick_sum (i j : Fin d) : plane (tick i j)=1 := by
  unfold plane tick
  simp only [sumI_mul,sumI_delta,Nat.mul_one]

def Apart (i j k l : Fin d) := (i≠k ∨ j≠l) ∧ (i≠l ∨ j≠k)

theorem two_edges (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d)
    (ij : i≠j) (kl : k≠l) (e : Apart i j k l) :
    2*room L s f i j+2*room L s f k l≤plane (room L s f) := by
  let g := room L s f
  have r (x y) : g x y=g y x := room_rev L s f x y
  have z (x y) :
      g i j*(tick i j x y+tick j i x y)+g k l*(tick k l x y+tick l k x y)≤g x y := by
    have a := r j i
    have b := r l k
    unfold tick
    unfold Apart at e
    by_cases xi : x=i <;> by_cases xj : x=j <;>
      by_cases xk : x=k <;> by_cases xl : x=l <;> simp [xi,xj,xk,xl] <;> grind
  have b : plane (fun x y => g i j*(tick i j x y+tick j i x y)+
      g k l*(tick k l x y+tick l k x y)) ≤ plane g :=
    sumI_mono (fun x => sumI_mono (z x))
  rw [plane_sum,plane_mul,plane_mul,plane_sum,plane_sum,tick_sum,tick_sum,tick_sum,tick_sum] at b
  change 2*g i j+2*g k l≤plane g
  omega

end Ternary.Bushlark
