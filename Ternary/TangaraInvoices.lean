import Ternary.TangaraClip

/-! The heavy exceptions are now charged at the last resampled axis. -/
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

noncomputable def invoices (L : List (Box d)) (r : Nat) : Triple d :=
  fun i j k => Brant.tally (fun v => linePrice L r k v * Brant.good L i j k v)

noncomputable def paid (L : List (Box d)) (r : Nat) : Triple d :=
  fun i j k => Brant.tally (clipped L r i j k)

noncomputable def flow (L : List (Box d)) (r : Nat) := triples (paid L r)

theorem one_invoice (h : Double L) (hd : 1≤d) (r : Nat) (i j k : Fin d) :
    invoices L r i j k ≤
      Brant.tally (fun x => linePrice L r k x * rain L i j k x) +
      d*(fee L j k i + fee L i k j + fee L i j k) +
      2*paid L r i j k + 2*paid L r j i k := by
  have ht := census_mono 1 1 (clip_charge h hd r i j k)
  simp only [census_add,census_mul] at ht
  apply Nat.le_trans ht
  apply Nat.add_le_add _ (alt_cost _ _)
  apply Nat.add_le_add _ (alt_cost _ _)
  exact Nat.le_refl _

theorem invoices_bound (h : Double L) (hd : 1≤d) (r : Nat) :
    triples (invoices L r) ≤ 64*(r+2)*d^3*haze L + 18*d^3*mass L + 4*flow L r := by
  have e := triple_mono (one_invoice h hd r)
  rw [triple_add,triple_add,triple_add,triple_mul,triple_add,triple_add,
    roll (fee L),swap_back (fee L),triple_mul,triple_mul,swap_front (paid L r)] at e
  have b := Nat.mul_le_mul_left d (fee_cap h)
  have := wet_triple hd L r
  unfold flow
  grind

end Ternary.Tangara
