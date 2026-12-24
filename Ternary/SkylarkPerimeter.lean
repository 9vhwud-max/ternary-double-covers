import Ternary.SkylarkInside

/-! An odd pair graph isolated from the centre costs more after deletion. -/
namespace Ternary.Skylark
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}
open Wagtail Nuthatch

variable {A B : Fin d → Fin d → Fin d → Nat}

theorem remove_pivot (h : Xij L i j = 0 → A i j s=0) :
    sumI (trim L s A i j) + A i j s ≤ sumI (A i j) := by
  have t (k) : trim L s A i j k + A i j s * base s k ≤ A i j k := by
    by_cases e : k=s
    · subst k; unfold trim base; grind
    simp only [base,e,ite_false,Nat.mul_zero,Nat.add_zero]
    unfold trim; split <;> omega
  have u := sumI_mono t
  rwa [sumI_add,sumI_mul,base_sum,Nat.mul_one] at u

theorem pivot_credit (H : Hub L s o) (F : Routing L s f) (g : ∀ i, Xij L s i=0)
    (i j : Fin d) : sumI (trim L s (reserve L) i j) + 2*votes s f i j ≤
      sumI (reserve L i j) := by
  have y : Xij L i j = 0 → reserve L i j s = 0 := by
    intro p; simp [reserve,Wagtail.slice,p,rate]
  have t := remove_pivot y
  have z := (vote_price H F i j).2.2
  by_cases a : s=i
  · subst i; rw [g] at z; omega
  by_cases b : s=j
  · subst j; rw [Xij_symm,g] at z; omega
  have x : reserve L i j s = rate (Xij L i j) := by
    simp [reserve,Wagtail.slice,a,b,Xij_symm L i s,Xij_symm L j s,g]
  unfold rate at x; omega

theorem inner_odd (hd : 4 ≤ d) (H : Hub L s o) (F : Routing L s f) (g : ∀ i, Xij L s i=0)
    (ev : (d-1)%2=1) (c : C L 2=2*(d-1)+1) :
    5*(d-1)*(d-3) ≤ 5+sumT (premium L s) := by
  have a := core_demand (L:=L) (A:=offer L s o) s (fun ik u => gap_paid H ik u)
  have b := trim_bill (L:=L) (A:=offer L s o) (B:=reserve L) s
    (fun i j k => by have := sound H i j k; have := extra_cost L i j k; omega)
  have t := sumI_mono (fun i => sumI_mono (pivot_credit H F g i))
  simp only [sumI_add,sumI_mul] at t
  change sumT (trim L s (reserve L)) + 2*plane (votes s f) ≤ sumT (reserve L) at t
  rw [vote_total] at t
  have z := ledger hd H F
  have w := odd_room H F ev c
  rw [c] at z
  have q : 5*(8*(d-1)*(d-2)+12*(d-1)+2*d)+20 =
      5*((d+2)*(2*(2*(d-1)+1))) + 20*(d-1)*(d-3) := by
    have m : d-1+1=d := by omega
    have n : d-2+2=d := by omega
    have r : d-3+3=d := by omega
    grind
  rw [Nat.mul_assoc 5]
  rw [Nat.mul_assoc 20] at q
  omega

end Ternary.Skylark
