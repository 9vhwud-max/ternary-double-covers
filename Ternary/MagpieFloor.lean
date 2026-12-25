import Ternary.DipperDepth

/-! Round every wedge to the largest even charge supported by its mass. -/
namespace Ternary.Magpie
open Lower Chart
set_option maxHeartbeats 930000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail

def wage (p r t : Nat) := 2*((p+r)/3)+2*t

theorem wage_rev (p r t : Nat) : wage p r t = wage r p t := by unfold wage; omega

theorem wage_one {p r t : Nat} (u : 3 ≤ p) : 2 ≤ wage p r t := by unfold wage; omega

theorem wage_two {p r t : Nat} (u : 3 ≤ p) (v : 3 ≤ r) : 4 ≤ wage p r t := by
  unfold wage; omega

theorem floor_pay {p r t x y : Nat} (hy : y≤1)
    (a : 3*x≤3*y+2*p+2*r+4*t)
    (b : x%2≠y → 3*x+3≤2*p+2*r+4*t) :
    x≤wage p r t+y := by
  unfold wage
  by_cases e : x%2=y
  · omega
  have := b e; omega

theorem sharp_wedge (H : Hub L s o) (D : Distinct i j k) (q : Xij L i k=0) :
    cells L s o i j k ≤ wage (Xij L i j) (Xij L j k) (count L i j k)+base s j := by
  have b : base s j ≤ 1 := by unfold base; split <;> decide
  have e : Xi L j=3*base s j := by
    by_cases u : j=s
    · subst j; simp [base,H.center]
    simp [base,u,H.rest j u]
  apply floor_pay b _ (Nuthatch.margin H D q)
  rw [← e]; exact all_cost H D q

end Ternary.Magpie
