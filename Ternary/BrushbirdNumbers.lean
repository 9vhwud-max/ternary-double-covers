import Ternary.BrushbirdForce

/-! Rounded and exponential bounds; a simultaneous four-scale example. -/
namespace Ternary.Brushbird
open Lower Chart
set_option maxHeartbeats 3480000
set_option maxRecDepth 4096

open Greylag Cisticola
variable {a d : Nat} {A : List (Box d)} {L : List (Box (d+1))}
variable {i : Fin (d+1)}
open Hawkfinch
variable {b k s : Nat}
/-- The integer ceiling in the stopping inequality. -/
def lower (k a δ : Nat) :=
  (force k a 15 δ * force k a 15 δ+Catbird.factor k a-1)/Catbird.factor k a

theorem ceiling {δ : Nat} (T : Schedule d) (u : Double A) (z : d=6+k)
    (p : 0<a) (q : a≤15) (m : A.length+δ≤2^d) :
    lower k a δ≤collect a k T A := by
  have h := under six T u z p q m
  unfold lower
  by_cases w : Catbird.factor k a=0
  · simp [w]
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (show 0<Catbird.factor k a by omega)).mpr
  rw [Nat.succ_mul,Nat.mul_comm (collect a k T A)]
  omega

theorem example10 (T : Schedule 10) {A : List (Box 10)} (u : Double A)
    (m : A.length≤2^10) :
    840≤collect 1 4 T A ∧ 187≤collect 2 4 T A ∧
      37≤collect 4 4 T A ∧ 5≤collect 8 4 T A := by
  have f (a : Nat) (p : 0<a) (q : a≤15) :=
    ceiling (δ:=0) (k:=4) T u rfl p q m
  exact ⟨f 1 (by decide) (by decide),f 2 (by decide) (by decide),
    f 4 (by decide) (by decide),f 8 (by decide) (by decide)⟩

theorem exponential (T : Schedule d) (u : Double A) (z : d=6+k)
    (p : 0<a) (q : a≤15) (m : A.length≤2^d) :
    9^k*((15-a)*(15-a))≤4^k*(9*(a*a))*collect a k T A := by
  have h := under (δ:=0) six T u z p q m
  have e : 3^k*(15-a)≤force k a 15 0 := Nat.le_add_right _ _
  have l := Nat.le_trans (Antpitta.square e) h
  rw [Nat.mul_mul_mul_comm (3^k) (15-a) (3^k) (15-a),←Nat.mul_pow] at l
  exact Nat.le_trans l
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le (4^k) (3^k))))

end Ternary.Brushbird
