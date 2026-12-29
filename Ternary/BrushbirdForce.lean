import Ternary.BrushbirdCollect

/-! An unrestricted quantitative multiscale condition on a putative small cover. -/
namespace Ternary.Brushbird
open Lower Chart
set_option maxHeartbeats 3480000
set_option maxRecDepth 4096

open Greylag Cisticola
variable {a d : Nat} {A : List (Box d)} {L : List (Box (d+1))}
variable {i : Fin (d+1)}
open Hawkfinch
variable {b k s : Nat}
theorem six : Floor 6 15 := by
  intro B h
  exact Galah.lower6 h

theorem bound (T : Schedule d) (u : Double A) (z : d=6+k) (p : 0<a) (q : a≤15) :
    Catbird.Budget k a 15 d A.length (collect a k T A) :=
  collect_bound six p q T u z

def force (k a b δ : Nat) := 3^k*(b-a)+2^k*(a+δ)

theorem under {δ : Nat} (h : Floor s b) (T : Schedule d) (u : Double A)
    (z : d=s+k) (p : 0<a) (q : a≤b) (m : A.length+δ≤2^d) :
    force k a b δ * force k a b δ ≤ Catbird.factor k a * collect a k T A := by
  have c := Nat.mul_le_mul_left (2^k) m
  rw [Nat.mul_add] at c
  have y : force k a b δ≤Catbird.demand k a b d A.length := by
    simp only [force,Catbird.demand,Nat.mul_add]
    omega
  exact Nat.le_trans (Antpitta.square y) (collect_bound h p q T u z)

theorem force15 {δ : Nat} (T : Schedule d) (u : Double A) (z : d=6+k)
    (p : 0<a) (q : a≤15) (m : A.length+δ≤2^d) :
    (3^k*(15-a)+2^k*(a+δ))^2 ≤ (4^k-3^k)*(9*(a*a))*collect a k T A := by
  rw [Nat.pow_two]
  exact under six T u z p q m

end Ternary.Brushbird
