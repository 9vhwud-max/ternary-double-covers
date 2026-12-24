import Ternary.AvocetFourteen
import Ternary.LinnetLift

/-! A price of step sixteen in dimension five, with a smaller point coefficient. -/
namespace Ternary.Avocet
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch


def low (a b c t : Nat) := 99*a+86*b+60*c+24*t

private theorem settle {a b c t y z : Nat}
    (v : a+2*b+4*c+8*t+16*y+32*z=486)
    (p : 390 ≤ 41*a+34*b+20*c+8*t)
    (u : 690 ≤ 35*a+38*b+36*c+24*t)
    (g : 6 ≤ 3*a+2*b)
    (h5 : a=0 → b=5 → 6≤c)
    (h7 : a=0 → b=7 → 5≤c+2)
    (q : a=2 → b=2 → 30≤3*c+8)
    (r : a=2 → b=4 → 5≤c+1)
    (s : a=4 → b=1 → 10≤c+2)
    (w : a=6 → b=0 → c=0 → 22≤t) :
    1122 ≤ low a b c t := by
  unfold low
  apply Nat.le_of_not_gt
  intro e
  have bound : 8*a+6*b+3*c ≤ 52 := by
    have m : (99*a+86*b+60*c+24*t)%16=2 := by
      clear p u g h5 h7 q r s w e; omega
    have m' : 99*a+86*b+60*c+24*t≤1106 := by omega
    omega
  rcases (show a=0 ∨ a=2 ∨ a=4 ∨ a=6 by omega) with ha|ha|ha|ha
  · rcases (show b=3 ∨ b=5 ∨ b=7 by omega) with hb|hb|hb
    · omega
    · have := h5 ha hb; omega
    · have := h7 ha hb; omega
  · rcases (show b=0 ∨ b=2 ∨ b=4 ∨ b=6 by omega) with hb|hb|hb|hb
    · omega
    · have := q ha hb; omega
    · have := r ha hb; omega
    · omega
  · rcases (show b=1 ∨ b=3 by omega) with hb|hb
    · have := s ha hb; omega
    · omega
  have hb : b=0 := by omega
  have hc : c=0 := by omega
  have := w ha hb hc
  omega

theorem price {L : List (Box 5)} (h : Double L) :
    1122 ≤ low (C L 0) (C L 1) (C L 2) (C L 3) :=
  settle (vol5 h) (Linnet.price h) (lift_three h) (Hazel.base_price h)
    (Yarrow.sparse h (by decide)).2.1 (seven (by decide) h)
    (two_two h) (two_four (by decide) h) (four_one h)
    (Myrtle.points_gap (by decide) h)

def fee (k : Nat) := [99,86,60,24,0,0].getD k 0

def base : Quote 5 :=
  ⟨fee,1122,fun L h => by
    rw [sum5]
    change 1122 ≤ 99*C L 0 + 86*C L 1 + 60*C L 2 + 24*C L 3 + 0*C L 4 + 0*C L 5
    simpa [low] using price h⟩

theorem sharp :
    ∃ L : List (Box 5), Double L ∧ L.length = 43 ∧
        low (C L 0) (C L 1) (C L 2) (C L 3) = 1122 := by
  refine ⟨Linnet.sample,Linnet.sample_double,Linnet.sample_ranks.1,?_⟩
  obtain ⟨_,a,b,c,t,_⟩ := Linnet.sample_ranks
  rw [a,b,c,t]
  decide +kernel

end Ternary.Avocet
