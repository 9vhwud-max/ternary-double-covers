import Ternary.WhiskerwingCubic

/-! A one-index saving on a product of two payments. -/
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

abbrev Charge (d : Nat) := Fin d → Fin d → Fin d → Weight d

noncomputable def plusDiag (L : List (Box d)) : Charge d := fun i k l z =>
  dirty L i k l z + (if l=k then 1 else 0)*countAt L z

theorem scalar {a b h i j r s d : Nat} (ha : a ≤ d) (hb : b ≤ d)
    (hi : a ≤ r) (hj : a ≤ s) (tr : 1 ≤ h+i+j) :
    a*b ≤ d^2*h + d*(s*i) + d*(r*j) := by
  have t := Nat.mul_le_mul_left (a*b) tr
  have hh := Nat.mul_le_mul_right h (Nat.mul_le_mul ha hb)
  have ik := Nat.mul_le_mul_right i (Nat.mul_le_mul hj hb)
  have jk := Nat.mul_le_mul_right j (Nat.mul_le_mul hi hb)
  grind

/-- At the diagonal the occupied centre pays instead of a failure of cleanliness. -/
theorem local_pair (h : Double L) (f : Weight d) (i j k l : Fin d) (z : Window d) :
    coin L f i j k z * coin L f i j l z ≤
      d^2 * shower L i j k l z +
      d*(purse L f j k z * plusDiag L i k l z) +
      d*(purse L f i k z * dirty L j k l z) := by
  by_cases a : coin L f i j k z=0
  · rw [a,Nat.zero_mul]; exact Nat.zero_le _
  by_cases b : coin L f i j l z=0
  · rw [b,Nat.mul_zero]; exact Nat.zero_le _
  have p := pin_of_payment (Nat.pos_of_ne_zero a)
  have q := pin_of_payment (Nat.pos_of_ne_zero b)
  obtain ⟨ta,ti,tj⟩ := caps L f i j k z
  apply scalar ta (caps L f i j l z).1 ti tj
  by_cases e : k=l
  · unfold plusDiag
    rw [ite_eq_left e.symm,Nat.one_mul,p.2]; omega
  have := wash h p.1 q.1 e
  unfold plusDiag
  omega

end Ternary.Topaza
