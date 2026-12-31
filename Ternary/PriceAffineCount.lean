import Ternary.PriceMapActual

/-! Two distinct active slots exhaust a physical point. -/
namespace Ternary.PriceAffine
open Cycle Lift
set_option maxHeartbeats 8670000
set_option maxRecDepth 8676

open Rustywing (Hue)
open Marshjay (Colors Bits)
open Larkjay
open Rainjay (observe see_edit)
open Bronzejay (Six Atlas)
open TagProjection
open PriceTerm (live Drop)
open PriceEnd (Clean)
variable {d : Nat}
open PriceMap (Plane Cross)
theorem pick (f : Six → Nat) (c : sum6 f=2) : ∃ s, 0<f s := by
  apply Classical.byContradiction
  intro h
  have q (s : Six) : f s=0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt fun p => h ⟨s,p⟩)
  simp only [sum6,q] at c
  contradiction

theorem two_only {f : Six → Nat} {s t : Six} (c : sum6 f=2)
    (e : s≠t) (p : 0<f s) (q : 0<f t) (w : Six) (v : 0<f w) : w=s ∨ w=t := by
  apply Classical.byContradiction
  intro g
  have z : w≠s := fun h => g (.inl h)
  have y : w≠t := fun h => g (.inr h)
  let a := fun x : Six => if x=s then (1:Nat) else 0
  let b := fun x : Six => if x=t then (1:Nat) else 0
  let r := fun x : Six => if x=w then (1:Nat) else 0
  have h (x : Six) : a x+b x+r x≤f x := by
    unfold a b r
    split <;> split <;> split <;> grind
  have k := sum_le _ _ h
  rw [sum_add,sum_add,c] at k
  unfold a b r at k
  rw [one6,one6,one6] at k
  contradiction

theorem colors {a b c : Hue} (e : a≠b) (f : a≠c) (g : b≠c)
    {r : Hue} (u : r≠b) (v : r≠c) : r=a := by
  unfold Hue at *
  omega

end Ternary.PriceAffine
