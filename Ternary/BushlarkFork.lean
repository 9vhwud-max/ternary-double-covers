import Ternary.BushlarkLoss

/-! Two positive arms leave only one possible gap. -/
namespace Ternary.Bushlark
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis Wattlebird

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

theorem cap16 (L : List (Box d)) (s : Fin d) (o : Fin d → Z)
    (u : 0<Xij L i k) (v : 0<Xij L j k) : Six (clipped L s o) i j k≤16 := by
  have q : clipped L s o i j k=0 := by
    rw [clipped,shut L s o (fun e => by omega)]; simp
  have r : clipped L s o j i k=0 := by
    rw [clipped,shut L s o (fun e => by omega)]; simp
  have p : clipped L s o i k j≤8 := Nat.min_le_left _ _
  rw [Six,rev_clip L s o k i j,rev_clip L s o j k i,rev_clip L s o k j i]
  omega

theorem two_reserves (L : List (Box d)) (D : Distinct i j k)
    (a : 2≤Xij L i k) (b : 2≤Xij L j k) :
    8≤Six (Wagtail.reserve L) i j k ∧
      (4≤Xij L i k → 4≤Xij L j k → 16≤Six (Wagtail.reserve L) i j k) ∧
      (5≤Xij L i k → 5≤Xij L j k →
        4*(Xij L i k/2)+4*(Xij L j k/2)≤Six (Wagtail.reserve L) i j k) := by
  rw [Six,reserve_rev L j i k,reserve_rev L k i j,reserve_rev L k j i]
  rw [Wagtail.reserve,Wagtail.reserve,Wagtail.reserve]
  simp only [D.1,D.1.symm,D.2.1,D.2.1.symm,D.2.2,D.2.2.symm,or_self,ite_false,
    Xij_symm L k i,Xij_symm L k j,Xij_symm L j i,Wagtail.slice,rate]
  split <;> split <;> split <;> omega

end Ternary.Bushlark
