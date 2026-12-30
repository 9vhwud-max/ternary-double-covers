import Ternary.TangaraOrdered

/-! Charging a collision to the last line when a heavy site exists. -/
namespace Ternary.Topknot
open Lower Chart
set_option maxHeartbeats 5830000
set_option maxRecDepth 5836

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
open Tangara

noncomputable def cross (L : List (Box d)) (r : Nat) : Quad d :=
  fun i j k l => Brant.tally (fun z => clipped L r i j k z * clipped L r i j l z)

theorem split_cost (h : Double L) (r : Nat) (i j k l : Fin d) (z : Window d) :
    clipped L r i j k z * clipped L r i j l z ≤
      d*(linePrice L r l z * shower L i j k l z) +
      d*(purse L (tariff L r) j k z * plusDiag L i k l z) +
      d*(purse L (tariff L r) i k z * dirty L j k l z) := by
  by_cases w : shower L i j k l z=0
  · have t := local_pair h (tariff L r) i j k l z
    rw [w,Nat.mul_zero] at t ⊢
    exact Nat.le_trans (Nat.mul_le_mul (Nat.min_le_left ..) (Nat.min_le_left ..)) t
  have a : clipped L r i j k z ≤ d :=
    Nat.le_trans (Nat.min_le_left ..) (caps L (tariff L r) i j k z).1
  have b : clipped L r i j l z ≤ linePrice L r l z * shower L i j k l z := by
    have := Nat.mul_le_mul_left (linePrice L r l z) (Nat.one_le_iff_ne_zero.mpr w)
    rw [Nat.mul_one] at this
    exact Nat.le_trans (Nat.min_le_right ..) this
  have := Nat.mul_le_mul a b
  omega

theorem cross_cost (h : Double L) (r : Nat) (i j k l : Fin d) :
    cross L r i j k l ≤
      d*Brant.tally (fun x => linePrice L r l x * shower L i j k l x) +
      d*charged L (tariff L r) (plusDiag L) i j k l +
      d*charged L (tariff L r) (dirty L) j i k l := by
  have t := census_mono 1 1 (split_cost h r i j k l)
  simp only [census_add,census_mul] at t
  exact t

theorem cross_total (h : Double L) (hd : 1≤d) (r : Nat) :
    quads (cross L r) ≤ 50*(r+1)*d^4*mass L + 256*(r+2)*d^5*haze L := by
  have e := quad_mono (cross_cost h r)
  rw [quad_add,quad_add,quad_mul,quad_mul,quad_mul,
    swap_rows (charged L (tariff L r) (dirty L))] at e
  have hf (x : Window d) : tariff L r x * degree L x ≤ (r+1)*d := quote_bill (degree_cap L x) r
  have a := Nat.mul_le_mul_left d (Nat.le_trans (pack hf (plusDiag L))
    (Nat.mul_le_mul_left _ (plus_sum h)))
  have b := Nat.mul_le_mul_left d (Nat.le_trans (pack hf (dirty L))
    (Nat.mul_le_mul_left _ (dirty_sum h)))
  have := Nat.mul_le_mul_left d (wet_quad hd L r)
  grind

end Ternary.Topknot
