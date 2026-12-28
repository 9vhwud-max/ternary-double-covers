import Ternary.BellminerQuote

/-! Account for the precise excess on each support. -/
namespace Ternary.Bellminer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis Wattlebird Bushlark

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

noncomputable def pooled (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :=
  min 8 (quote L s o i j k)

theorem below (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :
    Six (pooled L s o) i j k≤Six (clipped L s o) i j k := by
  have p (a b c : Fin d) : pooled L s o a b c ≤ clipped L s o a b c := by
    unfold pooled clipped quote; omega
  have := p i j k; have := p i k j; have := p j i k
  have := p j k i; have := p k i j; have := p k j i
  unfold Six; omega

theorem still_paid (H : Hub L s o) :
    plane (want s) ≤ plane (seen L s) + sumT (pooled L s o) := by
  have g (i k : Fin d) : want s i k ≤ seen L s i k + sumI (fun j => pooled L s o i j k) := by
    by_cases e : i=k
    · simp [want,e]
    unfold seen; split
    · next q =>
      rw [Nat.zero_add]
      exact bounded_sum _ (paid' H e q) (by unfold want; grind)
    omega
  have u : plane (want s) ≤ plane (fun i k => seen L s i k + sumI (fun j => pooled L s o i j k)) :=
    sumI_mono (fun i => sumI_mono (g i))
  rw [plane_sum] at u
  have z : plane (fun i k => sumI (fun j => pooled L s o i j k)) = sumT (pooled L s o) :=
    (turnT (pooled L s o)).symm
  rwa [z] at u

/-- Including the unspent part of each fork. -/
noncomputable def rebate (L : List (Box d)) (s : Fin d) (o : Fin d → Z)
    (i j k : Fin d) := 5*Six (Wagtail.reserve L) i j k+24*size3 L i j k-
    5*Six (pooled L s o) i j k

theorem audited (hd : 4≤d) (H : Hub L s o) (F : Routing L s f) :
    6*(20*(d-1)*(2*d+1) + 5*plane (room L s f)) + sumT (rebate L s o) ≤
      6*(10*(d+2)*C L 2 + 24*C L 3) := by
  have p := monoT (F:=fun i j k => 5*Six (pooled L s o) i j k + rebate L s o i j k)
    (G:=fun i j k => 5*Six (Wagtail.reserve L) i j k+24*size3 L i j k)
    (by intro i j k; have := local_price H i j k; have := below L s o i j k; unfold rebate; omega)
  rw [Myrtle.addT,Myrtle.addT,Myrtle.mulT,Myrtle.mulT,Myrtle.mulT,
    six_total,six_total,size_total] at p
  have := still_paid H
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

theorem rebate12 (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :
    rebate L s o i j k=rebate L s o j i k := by
  rw [rebate,rebate,size12 L i j,six12 (Wagtail.reserve L) i j,six12 (pooled L s o) i j]

theorem rebate23 (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :
    rebate L s o i j k=rebate L s o i k j := by
  rw [rebate,rebate,size23 L i j,six23 (Wagtail.reserve L) i j,six23 (pooled L s o) i j]

end Ternary.Bellminer
