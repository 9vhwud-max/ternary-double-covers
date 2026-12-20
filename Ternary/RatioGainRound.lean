import Ternary.RatioGainStars
/-! Integrality recovers lost crossing credit before summing over islands.
Two simultaneous choices of the thin-box price. -/
namespace Ternary.Active.Refine.Foot.Offset.RG
open Chart Lower Corner Cascade Toll Toll.Contact
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}


theorem marks (h : Double L) (w : Five L) (s : Island L K a i) :
    120*census 1 1 K + 40*subtotal K (single L) + subtotal K (thinMass L) +
      2*subtotal K (spare L) ≤
    120*subtotal K (count L) + 20*subtotal K (emptyAt L) + 32*subtotal K (lateHole L) := by
  have b (x) : 2 * (K x * sumI (fun j => Offset.bill L j x)) +
      12 * (K x * sumI (fun j => extra L j x)) ≤
    2 * (K x * spent L x) + 32 * (K x * lateHole L x) := by
    by_cases n : K x = 0
    · simp [n]
    have e : K x=1 := by have := s.binary x; omega
    have a := split_bill h w x
    have l := sum_extra L x
    have eq : occupied L x * late L x + lateHole L x = late L x := by
      unfold lateHole emptyAt occupied; split <;> simp
    simp only [spent,e,Nat.one_mul]; omega
  have t := census_mono 1 1 b
  simp only [census_add,census_mul] at t
  have y := local_marks h w s.closed
  have m := balance L K
  unfold due at y
  unfold subtotal at *
  dsimp only at y
  omega

private theorem arith {Z E P J S B H V : Nat}
    (lo : 10 ≤ E)
    (both : 20*Z ≤ 5832 + 13*E + 120*J)
    (small : E < 20 → 38*Z ≤ 9720 + 55*E)
    (clean : S=0 → J=0 → B=0 → 12 ≤ E)
    (res : 60*V + 24*S + 12*J + E ≤ 60*P + 10*Z + 10*B)
    (marks : 120*V + 40*S + H + 2*E ≤ 120*P + 20*Z + 32*B) :
    (1920*V + 676*S + H ≤ 1920*P + 318*Z + 552*B) ∧
    (5160*V + 1748*S + 29*H ≤ 5160*P + 856*Z + 1428*B) := by
  let U := 6*P + Z + B - 6*V
  have eq : U + 6*V = 6*P+Z+B := by unfold U; omega
  have t : 24*S + 12*J + E ≤ 10*U := by omega
  have y : 40*S + H + 2*E ≤ 20*U + 12*B := by omega
  suffices 2*Z + 676*S + H ≤ 320*U + 232*B ∧
      4*Z + 1748*S + 29*H ≤ 860*U + 568*B by omega
  clear marks res eq
  by_cases b : 20 ≤ E
  · omega
  have g := small (by omega)
  by_cases c : 1 ≤ J
  · omega
  by_cases d : 4 ≤ S
  · omega
  rcases (show S=0 ∨ S=1 ∨ S=2 ∨ S=3 by omega) with z|z|z|z
  · by_cases a : B=0
    · have := clean z (by omega) a; omega
    omega
  · omega
  · omega
  omega

theorem rounded (h : Double L) (w : Five L) (s : Island L K a i) :
    (1920*census 1 1 K + 676*subtotal K (single L) + subtotal K (thinMass L) ≤
      1920*subtotal K (count L) + 318*subtotal K (emptyAt L) + 552*subtotal K (lateHole L)) ∧
    (5160*census 1 1 K + 1748*subtotal K (single L) + 29*subtotal K (thinMass L) ≤
      5160*subtotal K (count L) + 856*subtotal K (emptyAt L) + 1428*subtotal K (lateHole L)) := by
  refine arith (local_min h w s) (global_cap h w s) ?_ ?_ (residual h w s) (marks h w s)
  · intro l
    have := low w s l
    have := defect h w s; omega
  intro a b c
  refine twelve h w s ?_
  unfold subtotal rebate lateHole at *
  simp only [Nat.mul_add,census_add]
  omega

end Ternary.Active.Refine.Foot.Offset.RG
