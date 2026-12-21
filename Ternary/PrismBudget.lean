import Ternary.PrismForce
import Ternary.PrismSix

namespace Ternary.Prism
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay
open scoped Classical
set_option maxHeartbeats 4000000

variable {d : Nat} {L : List (Box d)}

/-- No equality, order or common colour is required of the visible singleton
prefixes. All charges, including the low ones, are covered by siblings alone. -/
theorem clear {A : List (Box 6)} (v : Visible A) (h : Double A) (w : Five A) :
    270 ≤ fund (fun y => ¬VaultEx.slice y) (dark A) ∧
    census 1 1 (Junction.bill A) ≤ 12521 ∧
    census 1 1 (Junction.bill A) + 2059 ≤
      54 * fund (fun y => ¬VaultEx.slice y) (dark A) := by
  have t := Vault.prism_dark h w
  rw [outside v] at t
  have := coloured v h w
  omega

/-- The source count on one axis pays even if the complementary
windows on other axes are never used. -/
theorem supplied (h : Double L) (i : Fin d) :
    2 * census 1 1 (source L i) ≤ census 1 1 (dark L) := by
  have := paired h i
  have := VaultEx.cut (fun y => axis y i ≠ none) (dark L)
  omega

theorem payAll (h : Double L) (w : Five L) {t : Nat}
    (p : 2*t ≤ census 1 1 (dark L))
    (u : 12*4^d ≤ 420*t + 77*census 1 1 (residue L) +
       12*census 1 1 (Junction.large L)) :
    census 1 1 (Junction.bill L) ≤ 54*census 1 1 (dark L) + 21*census 1 1 (residue L) := by
  have := Vault.prism_dark h w
  omega

theorem volume (h : Double L) (w : Five L) :
    1800*4^d + 3150*census 1 1 (dark L) + 1155*census 1 1 (residue L) +
    180*census 1 1 (Junction.large L) + 44*census 1 1 (single L) +
    1540*census 1 1 (free L) + 660*census 1 1 (Junction.high L) +
    55*census 1 1 (Junction.spare L) ≤ 1980*(2^d*L.length) := by
  have := Vault.prism_dark h w
  have := reserve h w
  omega

theorem close (h : Double L) (w : Five L)
    (paid : census 1 1 (Junction.bill L) ≤
      54*census 1 1 (dark L) + 21*census 1 1 (residue L)) :
    2^d < L.length := by
  have := reserve h w
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl]
  omega

theorem enough (h : Double L) (w : Five L) (i : Fin d)
    (u : 4^d ≤ 35*census 1 1 (source L i)) : 2^d < L.length :=
  close h w (payAll h w (supplied h i) (by omega))

theorem necessary (h : Double L) (w : Five L) (small : L.length ≤ 2^d) (i : Fin d) :
    420*census 1 1 (source L i) + 77*census 1 1 (residue L) +
      12*census 1 1 (Junction.large L) < 12*4^d := by
  apply Nat.lt_of_not_ge;intro ge
  exact Nat.not_lt_of_ge small (close h w (payAll h w (supplied h i) ge))

end Ternary.Prism
