import Ternary.SlimbillBound

/-! Propagating the gain at four axes through four more dimensions. -/
namespace Ternary.Chattybird
open Lower Chart
set_option maxHeartbeats 5650000
set_option maxRecDepth 5656

open Meadowlark Mistletoebird
variable {d r : Nat}

theorem five {L : List (Box 5)} (h : StarLit L) : 39 ≤ L.length :=
  Meadowlark.step_bound (b:=21) (fun _ => Slimbill.four)
    [0,0,1,2,5,3] 403200 4032000
    rfl (by decide +kernel) (by decide +kernel) h

theorem six {L : List (Box 6)} (h : StarLit L) : 72 ≤ L.length :=
  Meadowlark.step_bound (b:=39) (fun _ => five)
    [0,0,40,72,176,355] 38707200 464486400
    rfl (by decide +kernel) (by decide +kernel) h

theorem seven {L : List (Box 7)} (h : StarLit L) : 133 ≤ L.length :=
  Meadowlark.step_bound (b:=72) (fun _ => six)
    [0,0,126,243,432,1110,1591] 290304000 4064256000
    rfl (by decide +kernel) (by decide +kernel) h

theorem eight {L : List (Box 8)} (h : StarLit L) : 247 ≤ L.length :=
  Meadowlark.step_bound (b:=133) (fun _ => seven)
    [0,0,900,1770,3265,4975,16275,10178] 4838400000 77414400000
    rfl (by decide +kernel) (by decide +kernel) h

end Ternary.Chattybird
