import Ternary.BaldibisPanel

/-! Combine the six two-star panels and four three-star lines. -/
namespace Ternary.Baldibis
open Lower Chart
set_option maxHeartbeats 2840000
set_option maxRecDepth 4096

open Poliolimnas
/-- The part of a three-dimensional prism in which at most one
additional star is used, and the lines feeding its three faces. -/
structure Prism (q : Cube) (f g h : Mat) : Prop where
  light : box q ≤ 40
  a : Even f (front q)
  b : Even g (middle q)
  c : Even h q

def lower (q : Cube) (f g h : Mat) := box q+sq f+sq g+sq h

theorem budget {q : Cube} {f g h : Mat} (r : Prism q f g h) :
    fee f (front q)+fee g (middle q)+fee h q≤3*lower q f g h+6 :=
  shell q f g h r.light r.a r.b r.c

section
variable {a b c d : Cube} {ab ac ad bc bd cd : Mat}

theorem six_panels (ha : Prism a ab ac ad) (hb : Prism b ab bc bd)
    (hc : Prism c ac bc cd) (hd : Prism d ad bd cd)
    (vab : Trigger ab (front a) (front b))
    (vac : Trigger ac (middle a) (front c))
    (vad : Trigger ad a (front d))
    (vbc : Trigger bc (middle b) (middle c))
    (vbd : Trigger bd b (middle d))
    (vcd : Trigger cd c d) :
    408+4*(halfPart ab + halfPart ac + halfPart ad + halfPart bc + halfPart bd + halfPart cd)
      ≤ 3*(lower a ab ac ad + lower b ab bc bd + lower c ac bc cd + lower d ad bd cd) := by
  have := budget ha;have := budget hb;have := budget hc;have := budget hd
  have := panel _ _ _ vab;have := panel _ _ _ vac;have := panel _ _ _ vad
  have := panel _ _ _ vbc;have := panel _ _ _ vbd;have := panel _ _ _ vcd
  omega

theorem four_edges {p q r s : Ltr → Nat}
    (a : Triple p cd bd bc) (b : Triple q (rev cd) ad ac)
    (c : Triple r (rev bd) (rev ad) ab) (d : Triple s (rev bc) (rev ac) (rev ab)) :
    72≤6*(tri p+tri q+tri r+tri s) +
      4*(halfPart ab + halfPart ac + halfPart ad + halfPart bc + halfPart bd + halfPart cd) := by
  have x := triple _ _ _ _ a
  have y := triple _ _ _ _ b
  have z := triple _ _ _ _ c
  have w := triple _ _ _ _ d
  simp only [reverse_half] at y z w
  omega

end

end Ternary.Baldibis
