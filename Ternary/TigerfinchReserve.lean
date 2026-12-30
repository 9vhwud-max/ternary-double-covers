import Ternary.TigerfinchCrest

/-! Simultaneous accounting at a mixture of stars and letters. -/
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

theorem at_receipt (hd : 1≤d) (hk : tick L v k=1) (r : Nat) :
    linePrice L r k v ≤ tariff L r v := by
  have hc : axis v k≠none := by intro e; simp [tick,e] at hk
  simp only [tick,ite_eq_right hc] at hk
  rw [linePrice,hk,Nat.mul_one]
  exact decreasing hd (crest_ge L hc) _

/-- At most one extra payment on all star directions together. -/
theorem line_budget (hd : 1≤d) (L : List (Box d)) (r : Nat) (v : Window d) :
    sumI (fun k => linePrice L r k v) ≤ (r+2)*d := by
  have p (k : Fin d) : linePrice L r k v ≤
      tariff L r v*tick L v k + d*ask L v k := by
    by_cases c : axis v k=none
    · have h : put v k none=v := by rw [←c,put_back]
      rw [linePrice,h]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (quote_cap hd r _)) (Nat.le_add_left ..)
    rw [linePrice,tick,ite_eq_right c]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (decreasing hd (crest_ge L c) _))
      (Nat.le_add_right ..)
  have he := sumI_mono p
  rw [sumI_add,sumI_mul,sumI_mul] at he
  have a : tariff L r v * sumI (tick L v) ≤ (r+1)*d := quote_bill (degree_cap L v) r
  have b := Nat.mul_le_mul_left d (capacity L v)
  grind

end Ternary.Tigerfinch
