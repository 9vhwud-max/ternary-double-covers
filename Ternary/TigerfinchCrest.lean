import Ternary.BluecapDensity

/-! One price for an entire line, including its star parent. -/
namespace Ternary.Tigerfinch
open Lower Chart
set_option maxHeartbeats 5800000
set_option maxRecDepth 5806

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {f : Weight d} {R : Nat}
open Whiskerwing
open Topaza
open Cloudfinch
open Bluecap

/-- The largest receipt count on the three letter children, even if v has a star. -/
noncomputable def crest (L : List (Box d)) (k : Fin d) (v : Window d) :=
  max (degree L (child v k 0)) (max (degree L (child v k 1)) (degree L (child v k 2)))

/-- This amount does not change on replacing the symbol in the k slot. -/
noncomputable def linePrice (L : List (Box d)) (r : Nat) (k : Fin d) (v : Window d) :=
  quoteAt d r (crest L k v) * ask L (put v k none) k

theorem line_fixed (L : List (Box d)) (r : Nat) (k : Fin d) (v : Window d) (a : Cut) :
    linePrice L r k (put v k a) = linePrice L r k v := by
  simp only [linePrice,crest,child,put_twice]

theorem crest_ge (L : List (Box d)) (hk : axis v k ≠ none) :
    degree L v ≤ crest L k v := by
  cases h : axis v k with
  | none => exact False.elim (hk h)
  | some a =>
    have hh : child v k a=v := by rw [child,←h,put_back]
    have hc : degree L (child v k a) ≤ crest L k v := by
      unfold crest
      have ha : a=0 ∨ a=1 ∨ a=2 := by omega
      rcases ha with rfl|rfl|rfl <;> omega
    rwa [hh] at hc

theorem decreasing (hd : 1≤d) {s t : Nat} (h : s≤t) (r : Nat) :
    quoteAt d r t ≤ quoteAt d r s := by
  by_cases e : s≤r
  · simpa only [quoteAt,ite_eq_left e] using quote_cap hd r t
  rw [quoteAt,quoteAt,ite_eq_right e,ite_eq_right (show ¬t≤r by omega)]
  exact Nat.add_le_add_right (Nat.div_le_div_left h (by omega)) _

theorem per_line (hd : 1≤d) (L : List (Box d)) (r : Nat) (k : Fin d) (v : Window d) :
    linePrice L r k v ≤ d := by
  have ha := Nat.le_trans (sumI_ge (ask L (put v k none)) k) (capacity L _)
  simpa only [linePrice,Nat.mul_one] using Nat.mul_le_mul (quote_cap hd r (crest L k v)) ha

end Ternary.Tigerfinch
