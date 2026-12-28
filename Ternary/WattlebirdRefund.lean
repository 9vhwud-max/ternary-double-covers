import Ternary.WattlebirdLocal

/-! Quantitative refunds from multiplicities and incidence reserves. -/
namespace Ternary.Wattlebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

/-- A symmetric correction from the finite demand for this support.
It retains the entire reserve, including the old 3--4 discount. -/
def over (L : List (Box d)) (i j k : Fin d) :=
  24*size3 L i j k + 5*Six (Wagtail.reserve L) i j k - 120

/-- Use either the correction from demand or the nonexceptional surplus. -/
noncomputable def refund (L : List (Box d)) (i j k : Fin d) :=
  max (over L i j k) (4*size3 L i j k-20*Sora.extra L i j k)

theorem local_price (H : Hub L s o) (i j k : Fin d) :
    5*Six (clipped L s o) i j k + refund L i j k ≤
      5*Six (Wagtail.reserve L) i j k + 24*size3 L i j k := by
  have p : Six (clipped L s o) i j k≤Six (offer L s o) i j k := by
    unfold Six clipped
    omega
  have := sound H i j k
  have := extra_cost L i j k
  have := cap24 H i j k
  unfold refund over
  omega

theorem refund_sum (H : Hub L s o) :
    30*sumT (clipped L s o)+sumT (refund L) ≤
      30*sumT (Wagtail.reserve L)+144*C L 3 := by
  have p := monoT (F:=fun i j k => 5*Six (clipped L s o) i j k + refund L i j k)
    (G:=fun i j k => 5*Six (Wagtail.reserve L) i j k+24*size3 L i j k) (local_price H)
  rw [Myrtle.addT,Myrtle.addT,Myrtle.mulT,Myrtle.mulT,Myrtle.mulT,
    six_total,six_total,size_total] at p
  omega

end Ternary.Wattlebird
