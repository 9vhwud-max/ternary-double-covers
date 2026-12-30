import Ternary.TopazaPack

/-! The joint second moment after packing. -/
namespace Ternary.Topaza
open Lower Chart
set_option maxHeartbeats 5770000
set_option maxRecDepth 5776

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {f : Weight d} {R : Nat}
open Whiskerwing

noncomputable def pairs (L : List (Box d)) (f : Weight d) : Quad d :=
  fun i j k l => Brant.tally (fun z => coin L f i j k z * coin L f i j l z)

theorem one_pair (h : Double L) (f : Weight d) (i j k l : Fin d) :
    pairs L f i j k l ≤ d^2*(256*haze L) +
      d*charged L f (plusDiag L) i j k l + d*charged L f (dirty L) j i k l := by
  have t := census_mono 1 1 (local_pair h f i j k l)
  simp only [census_add,census_mul] at t
  rw [show census 1 1 (shower L i j k l)=256*haze L from shower_count ..] at t
  exact t

theorem second (h : Double L) (hf : ∀ x, f x * degree L x ≤ R*d) :
    quads (pairs L f) ≤ 50*R*d^4*mass L + 256*d^6*haze L := by
  have e := quad_mono (one_pair h f)
  rw [quad_add,quad_add,quad_size,quad_mul,quad_mul,swap_rows (charged L f (dirty L))] at e
  have a := Nat.mul_le_mul_left d (Nat.le_trans (pack hf (plusDiag L))
    (Nat.mul_le_mul_left _ (plus_sum h)))
  have b := Nat.mul_le_mul_left d (Nat.le_trans (pack hf (dirty L))
    (Nat.mul_le_mul_left _ (dirty_sum h)))
  grind

end Ternary.Topaza
