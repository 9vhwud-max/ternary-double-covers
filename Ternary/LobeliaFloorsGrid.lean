import Ternary.LobeliaFloorsAffine

/-! The finite corner test outside the six exceptional shapes. -/
namespace Ternary.LobeliaFloors
open Cycle Lift
set_option maxHeartbeats 16920000
set_option maxRecDepth 16926

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile
open LobeliaRates
open LobeliaBid
open LobeliaPaired
open LobeliaCells
def threeCost (q a b c : Nat) :=
  priceFor q a b+priceFor q b c+priceFor q c a
/-- A sorted length triple need not receive an individual score if
    all three page floors alone pay the shift. -/
def Large (a b c : Nat) : Prop :=
  a≤b ∧ b≤c ∧ 9≤a+b+c ∧ (10≤a+b+c ∨ a=0 ∨ 7≤c)

def corners (q : Nat) : Prop :=
  ∀ a b c : Fin 10, Large a.val b.val c.val →
    Fits q a.val → Fits q b.val → Fits q c.val →
      27*fund≤threeCost q a.val b.val c.val

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 32000000 in
theorem clipped {q : Nat} (e : q=0 ∨ q=4 ∨ q=6) : corners q := by
  rcases e with rfl|rfl|rfl <;> unfold corners Large Fits <;> decide +kernel

theorem cap_price (q a b : Nat) :
    priceFor q (cap a).val (cap b).val ≤ priceFor q a b := by
  change priceFor q (min 9 a) (min 9 b) ≤ priceFor q a b
  unfold priceFor
  by_cases e : a+b≤6
  · rw [Nat.min_eq_right (show a≤9 by omega),Nat.min_eq_right (show b≤9 by omega)]
    exact Nat.le_refl _
  · simp only [show ¬min 9 a+min 9 b≤6 by omega,e,ite_false]; omega

end Ternary.LobeliaFloors
