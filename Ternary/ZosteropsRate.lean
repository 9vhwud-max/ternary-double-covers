import Ternary.ZosteropsCensus

/-! A reusable price certificate and its assigned-parent inequality. -/
namespace Ternary.Zosterops
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

variable {A B F : Nat}


/-- A price certificate for an individual list, simultaneously over the
sets of sampled axes. Further improvements need only change this input. -/
def Rate (L : List (Box d)) (A B F : Nat) : Prop :=
  ∀ (P : Nat) {Q : Nat}, 0<Q → ∀ {I : List (Fin d)}, I.Nodup →
    A*census P Q (meter L I) ≤
      B*census P Q (priceAt L I) + F*census P Q (countAt L)

theorem certified (h : Double L) {a : Nat} (ha : 1 ≤ a) :
    Rate L (demand a) (unitPrice a) (toll a) := by
  intro P Q hq I hi
  exact combined P hq h ha hi

def orderRate (A Q : Nat) := 6*A*Q
def rankRate (B P : Nat) := B*P
def fixedRate (F P : Nat) := F*P

theorem joint_block (h : Double L) (P : Nat) {Q : Nat} (hq : 0<Q)
    (pr : Rate L A B F) (hi : I.Nodup) :
    orderRate A Q * census P Q (orders L I) ≤
      rankRate B P * census P Q (priceAt L I) +
        fixedRate F P * census P Q (countAt L) +
        orderRate A Q * census P Q (fails L I) := by
  have := Nat.mul_le_mul_left (A) (invoice h P Q I)
  have := Nat.mul_le_mul_left P (pr P hq hi)
  unfold orderRate rankRate fixedRate
  grind

end Ternary.Zosterops
