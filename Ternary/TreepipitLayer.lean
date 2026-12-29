import Ternary.CopperbirdCube

/-! Dimension-specific nonpoint thresholds by certified rank inequalities. -/
namespace Ternary.Treepipit
open Lower Chart
set_option maxHeartbeats 3610000
set_option maxRecDepth 4096

open Meadowlark Mistletoebird
variable {r : Nat}
theorem four {L : List (Box 4)} (h : StarLit L) : 20 ≤ L.length :=
  Meadowlark.step_bound (b:=11) (fun _ => Copperbird.three)
    [0,0,1,2,3] 151200 1209600
    rfl (by decide +kernel) (by decide +kernel) h

theorem five {L : List (Box 5)} (h : StarLit L) : 37 ≤ L.length :=
  Meadowlark.step_bound (b:=20) (fun _ => four)
    [0,0,1,2,5,3] 403200 4032000
    rfl (by decide +kernel) (by decide +kernel) h

theorem six {L : List (Box 6)} (h : StarLit L) : 69 ≤ L.length :=
  Meadowlark.step_bound (b:=37) (fun _ => five)
    [0,0,40,72,176,355] 38707200 464486400
    rfl (by decide +kernel) (by decide +kernel) h

theorem seven {L : List (Box 7)} (h : StarLit L) : 129 ≤ L.length :=
  Meadowlark.step_bound (b:=69) (fun _ => six)
    [0,0,126,243,432,1110,1591] 290304000 4064256000
    rfl (by decide +kernel) (by decide +kernel) h

theorem eight {L : List (Box 8)} (h : StarLit L) : 241 ≤ L.length :=
  Meadowlark.step_bound (b:=129) (fun _ => seven)
    [0,0,900,1770,3265,4975,16275,10178] 4838400000 77414400000
    rfl (by decide +kernel) (by decide +kernel) h

end Ternary.Treepipit
