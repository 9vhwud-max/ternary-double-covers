import Ternary.WhiskerwingTransport

/-! A weighted cubic inequality retaining a charge per oriented pin. -/
namespace Ternary.Whiskerwing
open Lower Chart
set_option maxHeartbeats 5760000
set_option maxRecDepth 5766

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {f : Weight d} {R : Nat}

noncomputable def flux (L : List (Box d)) (f : Weight d) := triples (payment L f)
noncomputable def weighted (L : List (Box d)) (f : Weight d) :=
  Brant.tally (fun x => f x * (degree L x)^3)

theorem weighted_triples (h : Double L) (g : ∀ x, f x ≤ d) :
    triples (demand L f) ≤ 64*d^4*haze L + 18*d^3*mass L + 4*flux L f := by
  have e := triple_mono (transport h g)
  rw [triple_add,triple_add,triple_mul,triple_add,triple_add,triple_add,triple_size,
    roll (fee L),swap_back (fee L),triple_mul,triple_mul,swap_front (payment L f)] at e
  have b := Nat.mul_le_mul_left d (fee_cap h)
  unfold flux
  grind

theorem weighted_local (h : Double L) (g : ∀ x, f x ≤ d) (v : Window d) :
    f v * (degree L v)^3 ≤ 2*triples (fun i j k => f v * Brant.good L i j k v) +
      (6*d^3)*countAt L v := by
  have e := Nat.mul_le_mul_left (f v) (local_triples h v)
  have := Nat.mul_le_mul_right ((6*d^2)*countAt L v) (g v)
  rw [triple_mul]
  grind

theorem forward_cost (h : Double L) (g : ∀ x, f x ≤ d) :
    weighted L f ≤ 42*d^3*mass L + 128*d^4*haze L + 8*flux L f := by
  have e : weighted L f ≤ Brant.tally (fun v =>
      2*triples (fun i j k => f v * Brant.good L i j k v) + (6*d^3)*countAt L v) :=
    census_mono 1 1 (weighted_local h g)
  have s : Brant.tally (fun v => triples (fun i j k => f v * Brant.good L i j k v)) =
      triples (demand L f) := by simp only [triples,demand,tally_axes]
  rw [tally_add,tally_mul,tally_mul,s] at e
  have := weighted_triples h g
  unfold Brant.mass at *
  grind

end Ternary.Whiskerwing
