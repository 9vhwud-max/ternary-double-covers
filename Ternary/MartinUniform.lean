import Ternary.MartinRates

/-! No assumption on the number or support of rank-two boxes. -/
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
theorem all_costs (hd : 9≤d) (h : Double L) (a : C L 0=0) (b : C L 1=3) :
    10*(d-1)*(2*d-3) ≤ 5*(d-2)*C L 2+12*C L 3+10*(d%2) := by
  by_cases e : d=9
  · subst d
    have := nine h a b
    omega
  exact uniform (by omega) h a b

theorem ten {A : List (Box 10)} (h : Double A) (a : C A 0=0) (b : C A 1=3) :
    1530≤40*C A 2+12*C A 3 :=
  all_costs (by decide) h a b

end Ternary.Martin
