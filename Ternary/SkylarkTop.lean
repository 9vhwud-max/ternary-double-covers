import Ternary.NuthatchShift
import Ternary.AvocetPrice

/-! An integral lower price counting every top box twice. -/
namespace Ternary.Skylark
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096


open Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch

def low (a b c t : Nat) := 15*a+14*b+12*c+8*t

private theorem settle {a b c t y z : Nat}
    (v : a+2*b+4*c+8*t+16*y+32*z=486)
    (g : 6 ≤ 3*a+2*b)
    (u : 690 ≤ 35*a+38*b+36*c+24*t)
    (q : a=0 → b=3 → 52≤3*c+2*t) :
    250 ≤ low a b c t := by
  unfold low
  have r : (15*a+14*b+12*c+8*t)%16=10 := by clear g u q; omega
  apply Nat.le_of_not_gt
  intro p
  have e : 15*a+14*b+12*c+8*t ≤ 234 := by omega
  have s : 10*a+4*b ≤ 12 := by omega
  have := q (by omega) (by omega)
  omega

theorem price {L : List (Box 5)} (h : Double L) :
    250 ≤ low (C L 0) (C L 1) (C L 2) (C L 3) :=
  settle (vol5 h) (Hazel.base_price h) (lift_three h) (Zinc.rank_gap h)

def fee (k : Nat) := [15,14,12,8,0,0].getD k 0

def topQuote : Quote 5 :=
  ⟨fee,250,fun L h => by
    rw [sum5]
    change 250 ≤ 15*C L 0 + 14*C L 1 + 12*C L 2 + 8*C L 3 + 0*C L 4 + 0*C L 5
    simpa [low] using price h⟩

theorem top {L : List (Box 5)} (h : Double L) : 46 ≤ L.length+C L 5 := by
  have p := price h
  unfold low at p
  have q := sum5 L (fun _ => 1)
  rw [total_const] at q
  have r := vol5 h
  omega

end Ternary.Skylark
