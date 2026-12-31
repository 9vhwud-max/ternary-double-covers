import Ternary.BalanceHalfEven

/-! A single letter change contradicts parity of the total charge. -/
namespace Ternary.BalanceRare
open Cycle Lift
set_option maxHeartbeats 8240000
set_option maxRecDepth 8246

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open Bronzejay (Twice Balanced)
open Fernjay (erase mirror)
open BalanceWeight (Outside)
open BalanceCost (upper)
open BalanceSupport (Mark Valid Affine marked reserve)
open BalanceParity (tallyD)
open BalanceEdges (term coeff above high high_same)
open BalanceLift (Exhausted line fee)
open BalanceHalf (halfLine even)
theorem unit_axis {W : Atlas d} {g : Tables d} {E : Bits d} {e r : Colors d}
    (c : Exact W g) (m : Valid E e r) (p : Affine W g E e r)
    (z : Exhausted W g E e r) (x : Colors d) (a : ∀ i, x i≠e i ∧ x i≠r i) :
    ∃ i, halfLine W g E e r x i=1 := by
  have k : line W g E e r x=fun i => halfLine W g E e r x i+halfLine W g E e r x i :=
    funext fun i => even c m p z x i (a i).1 (a i).2
  have q := BalanceLift.balance c p z x
  rw [k,BalanceParity.add] at q
  exact BalanceParity.positive _ (by omega)

theorem impossible {W : Atlas d} {g : Tables d} {E : Bits d} {e r : Colors d}
    (c : Exact W g) (m : Valid E e r) (p : Affine W g E e r) :
    ¬Exhausted W g E e r := by
  intro z
  obtain ⟨x,a⟩ := TagSplit.avoid e r
  obtain ⟨i,u⟩ := unit_axis c m p z x a
  let y := put x i (e i)
  let f := halfLine W g E e r y
  have k : line W g E e r y i=1 := u
  have h (j : Fin d) (b : j≠i) : line W g E e r y j=f j+f j := by
    have w : y j=x j := other _ _ b
    exact even c m p z y j (by rw [w];exact (a j).1) (by rw [w];exact (a j).2)
  have t := BalanceParity.except_at _ _ i h
  rw [BalanceParity.add,BalanceLift.balance c p z y,k] at t
  omega

end Ternary.BalanceRare
