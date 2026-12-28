import Ternary.BaldibisBudget

/-! Incompatible four-prism caps with a positive central charge. -/
namespace Ternary.Baldibis
open Lower Chart
set_option maxHeartbeats 2840000
set_option maxRecDepth 4096

open Poliolimnas
section
variable {a b c d : Cube} {ab ac ad bc bd cd : Mat}

theorem forbidden {p q r s : Ltr → Nat} (z : Nat) (ha : Prism a ab ac ad) (hb : Prism b ab bc bd)
    (hc : Prism c ac bc cd) (hd : Prism d ad bd cd)
    (vab : Trigger ab (front a) (front b))
    (vac : Trigger ac (middle a) (front c))
    (vad : Trigger ad a (front d))
    (vbc : Trigger bc (middle b) (middle c))
    (vbd : Trigger bd b (middle d))
    (vcd : Trigger cd c d)
    (tp : Triple p cd bd bc) (tq : Triple q (rev cd) ad ac)
    (tr : Triple r (rev bd) (rev ad) ab) (ts : Triple s (rev bc) (rev ac) (rev ab))
    (za : 0<tri p+tri q+tri r+tri s+z)
    (ca : lower a ab ac ad + tri q+tri r+tri s+z ≤ 40)
    (cb : lower b ab bc bd + tri p+tri r+tri s+z ≤ 40)
    (cc : lower c ac bc cd + tri p+tri q+tri s+z ≤ 40)
    (ce : lower d ad bd cd + tri p+tri q+tri r+z ≤ 40) : False := by
  have t := six_panels ha hb hc hd vab vac vad vbc vbd vcd
  have w := four_edges tp tq tr ts
  omega

end

end Ternary.Baldibis
