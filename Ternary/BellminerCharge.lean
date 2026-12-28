import Ternary.BellminerAudit

/-! A two-four fork forces at least twenty units of lost supply. -/
namespace Ternary.Bellminer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis Wattlebird Bushlark

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

theorem backwards (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :
    pooled L s o i j k = pooled L s o k j i := by
  unfold pooled; rw [quote_rev L s o i j]

theorem dry (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (j : Fin d)
    (p : 0<Xij L i k) : pooled L s o i j k=0 := by
  rw [pooled,quote,shut L s o (fun e => by omega)]
  simp

theorem fork24 (H : Hub L s o) (D : Distinct i j k)
    (u : Xij L i j=2) (v : Xij L j k=4) :
    pooled L s o i j k ≤ 4+2*Sora.count L i j k := by
  by_cases q : Xij L i k=0
  · have r := all_cost H D q
    have h : Xi L j = 3*base s j := by
      by_cases p : j=s
      · subst j; simp [base,H.center]
      simp [base,p,H.rest j p]
    rw [h,u,v] at r
    unfold pooled quote; omega
  rw [dry L s o j (by omega)]; omega

theorem cost24 (H : Hub L s o) (D : Distinct i j k)
    (u : Xij L i j=2) (v : Xij L j k=4) :
    12≤Six (Wagtail.reserve L) i j k ∧ 20≤rebate L s o i j k := by
  have a : Wagtail.reserve L i j k=2 := by
    simp [Wagtail.reserve,D.2.1.symm,D.2.2.symm,Wagtail.slice,u,rate]
  have b : Wagtail.reserve L j k i=4 := by
    simp [Wagtail.reserve,D.1,D.2.1,Wagtail.slice,v,rate]
  have p : 12≤Six (Wagtail.reserve L) i j k := by
    rw [Six,reserve_rev L j i k,reserve_rev L k j i]; omega
  refine ⟨p,?_⟩
  have q := fork24 H D u v
  have r : Six (pooled L s o) i j k≤8+4*Sora.count L i j k := by
    rw [Six,backwards L s o k i j,backwards L s o j k i,backwards L s o k j i,
      dry L s o i (show 0<Xij L j k by omega),dry L s o k (show 0<Xij L i j by omega)]
    omega
  have w : size3 L i j k=Sora.count L i j k := ite_eq_left D
  unfold rebate; omega

end Ternary.Bellminer
