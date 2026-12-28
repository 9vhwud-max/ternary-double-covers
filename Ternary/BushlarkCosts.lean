import Ternary.BushlarkPairs

/-! Odd multiplicities and the price of a single unreturned choice. -/
namespace Ternary.Bushlark
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis Wattlebird

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

theorem raw (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d)
    (hd : 2≤d) (i j : Fin d) :
    4*Xij L i j+(d-2)*(Xij L i j%2) ≤
      seen L s i j+4*votes s f i j+room L s f i j := by
  have u := rate_bound L i j
  have e : (d+2)*Xij L i j + 2*rate (Xij L i j) =
      d*rate (Xij L i j)+4*Xij L i j+(d-2)*(Xij L i j%2) := by
    have x : d-2+2=d := by omega
    have y : Xij L i j=rate (Xij L i j)+Xij L i j%2 := by unfold rate; omega
    grind
  unfold room account
  omega

theorem blank_cost (L : List (Box d)) (s : Fin d) (i j : Fin d) :
    seen L s i j≤8 := by unfold seen want; grind

theorem odd_cost (hd : 4≤d) (H : Hub L s o) (F : Routing L s f)
    (ij : i≠j) (p : Xij L i j%2=1) : d≤room L s f i j+4 := by
  have g := raw L s f (by omega) i j
  have t := blank_cost L s i j
  have w := vote_price H F i j
  rw [p,Nat.mul_one] at g
  by_cases e : Xij L i j=1
  · have u : i=s ∨ j=s := by
      by_cases a : i=s
      · exact .inl a
      by_cases b : j=s
      · exact .inr b
      exact (no_unit H ij a b e).elim
    have : seen L s i j≤6 := by unfold seen want; grind
    omega
  omega

theorem cost4 (hd : 6≤d) (H : Hub L s o) (F : Routing L s f)
    (i j : Fin d) (p : Xij L i j=3 ∨ 5≤Xij L i j ∨ votes s f i j=1) :
    4≤room L s f i j := by
  have g := raw L s f (by omega) i j
  have := blank_cost L s i j
  have v := vote_price H F i j
  by_cases q : Xij L i j=3
  · rw [q,show 3%2=1 by decide,Nat.mul_one] at g
    omega
  rcases p with a|a|a
  · contradiction
  · omega
  · have := v.2.1 (by omega)
    omega

end Ternary.Bushlark
