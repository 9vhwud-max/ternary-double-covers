import Ternary.BushlarkLarge

/-! The exact unused payment of any one triple. -/
namespace Ternary.Bushlark
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis Wattlebird

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

/-- Exact payment loss on the six orders of a support. -/
noncomputable def loss (L : List (Box d)) (s : Fin d) (o : Fin d → Z)
    (i j k : Fin d) := 5*Six (Wagtail.reserve L) i j k+24*size3 L i j k-
    5*Six (clipped L s o) i j k

theorem full (hd : 4≤d) (H : Hub L s o) (F : Routing L s f) :
    6*(20*(d-1)*(2*d+1) + 5*plane (room L s f)) + sumT (loss L s o) ≤
      6*(10*(d+2)*C L 2 + 24*C L 3) := by
  have p := monoT (F:=fun i j k => 5*Six (clipped L s o) i j k + loss L s o i j k)
    (G:=fun i j k => 5*Six (Wagtail.reserve L) i j k+24*size3 L i j k)
    (by intro i j k; have := local_price H i j k; unfold loss; omega)
  rw [Myrtle.addT,Myrtle.addT,Myrtle.mulT,Myrtle.mulT,Myrtle.mulT,
    six_total,six_total,size_total] at p
  have := honor H
  have q := demand_sum s
  have r := ledger hd H F
  have u : (d+2)*(2*C L 2) = 2*((d+2)*C L 2) := by grind
  have g : 10*(d+2)*C L 2 = 10*((d+2)*C L 2) := Nat.mul_assoc _ _ _
  have v : 20*(d-1)*(2*d+1)+20*d+20 = 5*(8*d*d) := by
    have z : d-1+1 = d := by omega
    grind
  rw [u] at r
  rw [g]
  omega

theorem loss12 (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :
    loss L s o i j k=loss L s o j i k := by
  rw [loss,loss,size12 L i j,six12 (Wagtail.reserve L) i j,six12 (clipped L s o) i j]

theorem loss23 (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :
    loss L s o i j k=loss L s o i k j := by
  rw [loss,loss,size23 L i j,six23 (Wagtail.reserve L) i j,six23 (clipped L s o) i j]

theorem front_account (hd : 4≤d) (H : Hub L s o) (F : Routing L s f)
    (D : Distinct i j k) :
    20*(d-1)*(2*d+1)+5*plane (room L s f)+
      5*Six (Wagtail.reserve L) i j k+24*Sora.count L i j k ≤
    10*(d+2)*C L 2 + 24*C L 3+5*Six (clipped L s o) i j k := by
  have p := full hd H F
  have h := six_below D (loss L s o)
  have u := loss12 L s o j i k
  have v := loss23 L s o i k j
  have w := loss12 L s o k i j
  have x := loss23 L s o j k i
  have y := loss23 L s o k j i
  have z : size3 L i j k=Sora.count L i j k := ite_eq_left D
  have g : 6*loss L s o i j k≤sumT (loss L s o) := by unfold Six at h; omega
  rw [loss] at g
  omega

end Ternary.Bushlark
