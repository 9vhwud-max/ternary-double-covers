import Ternary.TangaraInvoices

/-! A weighted match count with the last direction distinguished. -/
namespace Ternary.Tangara
open Lower Chart
set_option maxHeartbeats 5820000
set_option maxRecDepth 5826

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
open Tigerfinch
open Grayhood

theorem ordered (L : List (Box d)) (r : Nat) (v : Window d) :
    sumI (fun k => share L r k v) ≤
      2*triples (fun i j k => linePrice L r k v * both L v i j k) := by
  have he (k : Fin d) : share L r k v ≤
      2*sumI (fun i => sumI (fun j => linePrice L r k v * both L v i j k)) := by
    simp only [sumI_mul,pairs_in_bins,share]
    rw [bins L v k]
    have hh := sq_amgm (sumI (bin L v k false)) (sumI (bin L v k true))
    have ht := Nat.mul_le_mul_left (linePrice L r k v*tick L v k) hh
    grind
  have g := sumI_mono he
  rw [sumI_mul] at g
  rw [←roll (fun i j k => linePrice L r k v * both L v i j k)]
  exact g

theorem ordered_net (h : Double L) (hd : 1≤d) (r : Nat) (v : Window d) :
    sumI (fun k => share L r k v) ≤
      2*triples (fun i j k => linePrice L r k v * Brant.good L i j k v) +
      (6*d^3)*countAt L v := by
  have hi (i j k : Fin d) : linePrice L r k v * both L v i j k ≤
      linePrice L r k v * Brant.good L i j k v + (d*countAt L v)*repeatFee i j k := by
    have := Nat.mul_le_mul_left (linePrice L r k v) (debit h v i j k)
    have := Nat.mul_le_mul_right (countAt L v*repeatFee i j k) (per_line hd L r k v)
    grind
  have he := triple_mono hi
  rw [triple_add,triple_mul,repeat_total] at he
  have := ordered L r v
  grind

theorem exposure_upper (h : Double L) (hd : 1≤d) (r : Nat) :
    exposure L r ≤ 42*d^3*mass L + 128*(r+2)*d^3*haze L + 8*flow L r := by
  have e := census_mono 1 1 (ordered_net h hd r)
  have s : Brant.tally (fun v =>
      triples (fun i j k => linePrice L r k v * Brant.good L i j k v)) =
      triples (invoices L r) := by simp only [triples,invoices,tally_axes]
  rw [census_add,census_mul,census_mul] at e
  have := invoices_bound h hd r
  simp only [exposure,Brant.mass,Brant.tally] at s this ⊢
  grind

end Ternary.Tangara
