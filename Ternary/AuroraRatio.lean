import Ternary.AuroraTable
import Ternary.SurgeFund

namespace Ternary.Aurora
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot Cascade RG Carrier
open scoped Classical
set_option maxHeartbeats 4000000

variable {d : Nat} {L : List (Box d)} {A : Bands d}

/-- Actual payment on the covered sites, counted only once. -/
noncomputable def spend (L : List (Box d)) (A : Bands d) (f : Table) (x : Window d) :=
  if ∃ i, Gold L i x then value A f x else 0

theorem budget (w : Five L) (q : Covers L A) {K} {f} (v : Valid K f) :
    K*census 1 1 (Junction.bill L) ≤ 6*census 1 1 (spend L A f) := by
  have p (x) : value A f x = spend L A f x + voidFee L A f x := by
    simp only [spend,voidFee];split <;> omega
  have a := congrArg (census 1 1) (funext p)
  rw [census_add] at a
  have := transfer w q v;omega

/-- Any number of components. The unused line revenue and the new
window prices are distinct. The empty selection is permitted. -/
noncomputable def cash (L : List (Box d)) :=
  Surge.profit L + 112*census 1 1 (free L) + 84*census 1 1 (residue L) +
    48*census 1 1 (Junction.high L) + 4*census 1 1 (Junction.spare L) +
    4*census 1 1 (PrismLow.slack L)

theorem strict (h : Double L) (w : Five L)
    {g : Fin d → Window d → Nat} (ok : ∀ i x, g i x ≤ Prism.source L i x)
    (fund : 4*census 1 1 (spend L (atlas L) menu) + 1080*Prism.chosen g ≤
      5*cash L + 1080*census 1 1 (Prism.seen g)) :
    2^d < L.length := by
  have := budget w (complete w) feasible
  have := Prism.union h ok
  have := Surge.surplus h w
  have := compulsory h
  unfold cash at fund
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

theorem pairTest (h : Double L) (w : Five L) (r : (atlas L).length ≤ 2)
    {g : Fin d → Window d → Nat} (ok : ∀ i x, g i x ≤ Prism.source L i x)
    (fund : 16766945*4^d + 283115520*Prism.chosen g ≤
      1310720*cash L + 283115520*census 1 1 (Prism.seen g) +
      1048576*census 1 1 (voidFee L (atlas L) menu)) :
    2^d < L.length := by
  have := two w (complete w) r
  have := Prism.union h ok
  have := Surge.surplus h w
  have := compulsory h
  unfold cash at fund
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

theorem ratio (h : Double L) (w : Five L) (r : (atlas L).length ≤ 2) :
    34395347 * 2^d < 37748736 * L.length := by
  have := two w (complete w) r
  have := reserve h w
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_left_comm _ 34395347,Nat.mul_left_comm _ 37748736,←Nat.mul_pow,
    show 2*2=4 by rfl];omega

theorem fourteen (h : Double L) (w : Five L) (e : d ≤ 14) :
    34395347 * 2^d < 37748736 * L.length := by
  have := width _ (complete w).1
  exact ratio h w (by omega)

end Ternary.Aurora
