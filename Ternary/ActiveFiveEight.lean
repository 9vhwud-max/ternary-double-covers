import Ternary.ActiveFiveTree
import Ternary.ActiveFiveEdges

/-! Improve the modular dimension-eight bound by a triangular integer cut. -/

namespace Ternary.Active.Modular
open Lower Chart Joint

private def fee8 (a b c d e f g k : Nat) : Nat :=
    a*(if k=0 then 1 else 0) +
    b*(if k=1 then 1 else 0) +
    c*(if k=2 then 1 else 0) +
    d*(if k=3 then 1 else 0) +
    e*(if k=4 then 1 else 0) +
    f*(if k=5 then 1 else 0) +
    g*(if k=6 then 1 else 0)

private theorem fee8_sum (L : List (Box 8)) (a b c d e f g : Nat) :
    total L (fun x => fee8 a b c d e f g (pairs x)) =
      a*C L 0 +
      b*C L 1 +
      c*C L 2 +
      d*C L 3 +
      e*C L 4 +
      f*C L 5 +
      g*C L 6 := by
  simp only [fee8,C,total_plus,total_scale]

private def unit8 (t v : Nat) := if t=v then 1 else 0

private theorem low_layer {L : List (Box 8)} (h : Modular L)
    (t n p a b c d e f g : Nat) (hp : 0<p)
    (hw : allWeight 8 (fun v => 50400*unit8 t v) 0 = p*n)
    (hb : ∀ k : Fin 9, budget 8 (unit8 t) k.val = p * fee8 a b c d e f g k.val) :
    n ≤ a*C L 0+b*C L 1+c*C L 2+d*C L 3+e*C L 4+f*C L 5+g*C L 6 := by
  have he (x : Box 8) : budget 8 (unit8 t) (pairs x) = p * fee8 a b c d e f g (pairs x) :=
    hb ⟨_,Nat.lt_succ_of_le (pairs_le x)⟩
  have hu := layer (unit8 t) h
  unfold budget at he
  simp only [he,hw,total_scale,fee8_sum] at hu
  exact Nat.le_of_mul_le_mul_left hu hp

private def w8 := fee8 15863400 13671000 11415600 9040500 6552000 4052160 1699200

private theorem cost_row : ∀ k : Fin 9,
    900*budget 8 (unit8 2) k.val + 4838400000*(8+k.val) + 2400*w8 k.val = 77414400000 := by
  decide +kernel

private theorem cap8 {L : List (Box 8)} (h : Modular L) (hm : L.length ≤ 247) :
    15863400*C L 0 +
      13671000*C L 1 +
      11415600*C L 2 +
      9040500*C L 3 +
      6552000*C L 4 +
      4052160*C L 5 +
      1699200*C L 6 ≤ 1146373200 := by
  have he (x : Box 8) :
      900*budget 8 (unit8 2) (pairs x) + 4838400000*(8+pairs x) + 2400*w8 (pairs x) =
        77414400000 := cost_row ⟨_,Nat.lt_succ_of_le (pairs_le x)⟩
  have hc := congrArg (total L) (funext he)
  rw [total_plus,total_plus,total_scale,total_scale,total_scale,total_const] at hc
  unfold w8 at hc
  rw [fee8_sum] at hc
  have hl : 1028764800 ≤ total L (fun x => budget 8 (unit8 2) (pairs x)) := by
    have := layer (unit8 2) h
    rw [show allWeight 8 (fun t => 50400*unit8 2 t) 0 = 1028764800 by decide +kernel] at this
    exact this
  have hs : 3192 ≤ total L (fun x => 8+pairs x) := slice_price (b:=133) (fun _ => seven) h
  omega

theorem eight_integer {L : List (Box 8)} (h : Modular L) : 248 ≤ L.length := by
  by_cases hm : 248 ≤ L.length
  · exact hm
  have hu := cap8 h (by omega)
  have h7 := low_layer h 7 72 16800 12 10 3 0 0 0 0
    (by decide) (by decide +kernel) (by decide +kernel)
  have h6 := low_layer h 6 252 50400 14 14 8 3 0 0 0
    (by decide) (by decide +kernel) (by decide +kernel)
  have h5 := low_layer h 5 4536 16800 84 98 81 57 24 0 0
    (by decide) (by decide +kernel) (by decide +kernel)
  have h4 := low_layer h 4 85050 3360 525 700 750 750 600 288 0
    (by decide) (by decide +kernel) (by decide +kernel)
  have h3 := low_layer h 3 476280 1440 980 1470 1925 2450 2800 2576 1600
    (by decide) (by decide +kernel) (by decide +kernel)
  simp only [Nat.zero_mul,Nat.add_zero] at h7 h6 h5 h4
  obtain ⟨ha,hb,hc⟩ := integer_cut h7 h6 h5 h4 h3 (by omega)
  exact False.elim (blank h ha hb hc)

end Ternary.Active.Modular
