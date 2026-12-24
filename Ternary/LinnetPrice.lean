import Ternary.UmberRepair

/-! An integral five-dimensional price, with the exact step of the price lattice. -/
namespace Ternary.Linnet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

def low (a b c t : Nat) := 41*a+34*b+20*c+8*t

/-- The residue of this price has a step of sixteen, not just two. -/
theorem residue {L : List (Box 5)} (h : Double L) :
    low (C L 0) (C L 1) (C L 2) (C L 3) % 16 = 6 := by
  have := vol5 h
  unfold low
  omega

private theorem test {a b c t y z : Nat}
    (v : a+2*b+4*c+8*t+16*y+32*z=486)
    (h : 6≤3*a+2*b) (g : 90≤15*a+14*b+6*c)
    (u : 690≤35*a+38*b+36*c+24*t)
    (b5 : a=0 → b=5 → 6≤c) (s : a=0 → b=3 → 8≤c) (w : a=0 → b=3 → 52≤3*c+2*t)
    (p : a=0 → b=3 → c=8 → 16≤t) :
    390 ≤ low a b c t := by
  apply Nat.le_of_not_gt
  intro hm
  unfold low at hm
  have e : 41*a+34*b+20*c+8*t≤374 := by
    clear b5 s w p h g u
    have : (41*a+34*b+20*c+8*t)%16=6 := by omega
    omega
  have bound : 11*a+8*b+3*c≤54 := by omega
  have ha : a=0 := by
    clear b5 s w p u e hm
    have : 7*a+2*b ≤18 := by omega
    apply Nat.eq_zero_of_le_zero
    apply Nat.le_of_not_gt
    intro he
    have : a = 2 := by omega
    have : b=0 ∨ b=2 := by omega
    rcases this with hb|hb <;> omega
  have hb : b=3 := by
    clear s w p u e hm
    have : b=3 ∨ b=5 := by omega
    rcases this with hb|hb
    · exact hb
    · have := b5 ha hb; omega
  have := s ha hb
  have := w ha hb
  have hc : c=8 := by omega
  have := p ha hb hc
  omega

theorem price {L : List (Box 5)} (h : Double L) :
    390 ≤ low (C L 0) (C L 1) (C L 2) (C L 3) :=
  test (vol5 h) (layers5 h).1 (layers5 h).2.1 (lift_three h)
    (Yarrow.sparse h (by decide)).2.1 (Yarrow.sparse h (by decide)).1 (Zinc.rank_gap h) (Spruce.sixteen h)

def fee (k : Nat) := [41,34,20,8,0,0].getD k 0

def base : Quote 5 :=
  ⟨fee,390,fun L h => by
    rw [sum5]
    change 390 ≤ 41*C L 0 + 34*C L 1 + 20*C L 2 + 8*C L 3 + 0*C L 4 + 0*C L 5
    simpa [low] using price h⟩

end Ternary.Linnet
