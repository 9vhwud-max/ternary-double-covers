import Ternary.CurrawongSix

/-! An exact six-dimensional balance and its equality case. -/
namespace Ternary.Chough
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}

/-- Equality in the global account forces simultaneous equality in the two low-rank rows. -/
theorem price_math {a b c m W f g : Nat}
    (id : 8*(W+f+4*g)+17*a+10*b+4*c=64*m+1458)
    (s : 6≤3*a+2*b) (d : 108≤18*a+14*b+6*c) :
    2*(W+f+4*g)+a≤16*m+346 ∧
    (W+f+4*g=8*m+173 → a=0 ∧ b=3 ∧ c=11) := by
  constructor
  · omega
  · intro e
    have z : a=0 := by omega
    have k : b=3 := by omega
    exact ⟨z,k,by omega⟩

/-- The inequality only uses two parallel triples and the first
three ranks of the parent. -/
theorem allowance {a m D w₁ w₂ f g n₁ n₂ q : Nat}
    (id : 2*(D+w₁+w₂+f+4*g)+a≤16*m+346)
    (x : 141≤w₁+n₁+2*g) (y : 141≤w₂+n₂+2*g)
    (u : n₁+n₂+q≤f) : 2*(D+q)+a+218≤16*m := by omega

def account (L : List (Box 6)) := Skylark.W L + C L 5 + 4*C L 6

theorem identity (h : Double L) :
    8*account L + 17*C L 0 + 10*C L 1 + 4*C L 2 = 64*L.length + 1458 := by
  unfold account Skylark.W
  rw [sum6 L (fun k => 6+k)]
  have := size6 L
  have := vol6 h
  omega

theorem limit (h : Double L) :
    2*account L + C L 0 ≤ 16*L.length+346 ∧
    (account L=8*L.length+173 → C L 0=0 ∧ C L 1=3 ∧ C L 2=11) := by
  exact price_math (W:=Skylark.W L) (f:=C L 5) (g:=C L 6) (identity h)
    (Hazel.base_price h) (Avocet.even_price (by decide) (by decide) h)

theorem widths (z : Six s t j a b c) (L : List (Box 6)) :
    Skylark.W L=depth L s+depth L t+depth L j+depth L a+depth L b+depth L c := by
  unfold Skylark.W
  rw [← total_depth,z.sum]

theorem child {B : List (Box 5)} (h : Double B) : 47≤B.length+C B 5 := by
  have := Canary.five B h
  have := size5 B
  have := vol5 h
  omega

end Ternary.Chough
