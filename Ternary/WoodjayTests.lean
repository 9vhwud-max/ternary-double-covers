import Ternary.WoodjayBias

/-! Open and frozen tests, allowing the pivot to be saturated. -/
namespace Ternary.Woodjay
open Cycle Lift
set_option maxHeartbeats 7320000
set_option maxRecDepth 7326

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord)
open Emberjay Treejay
open Nightsun (Family Marked tails forget Under)
variable {d k : Nat}
open Firejay

theorem hit_price (p : Bias) (s : Side) (h : 0<s.hit p.pivot) : 0<price p s := by
  cases s with
  | one a => exact Nat.mul_pos (by decide) (p.pos a)
  | omitOne a =>
    have n : p.pivot≠a := by
      intro r
      simp [Side.hit,r] at h
    have w : 2*p.w a≠p.M := fun q => n (p.tied a q).symm
    have v := p.cap a
    rw [price,residue]
    omega

def active (p : Bias) : Query where
  size := p.M
  hi := price p
  lo := floorPrice p
  z := tilt p
  step := tilt p
  point := p.pivot
  mass_ok := tilt_mass p
  split_hi := fun s => (split p s).1
  split_lo := fun s => (split p s).2
  multiple := by
    intro s
    cases s
    · exact Nat.dvd_zero _
    · exact Nat.dvd_refl _
  positive := fun s _ => hit_price p s

def fixed (p : Bias) (a : Hue) : Query where
  size := residue p a
  hi := fun s => residue p a*s.hit a
  lo := fun s => residue p a*s.hit a
  z := fun t => if t=a then (residue p a : Int) else 0
  step := fun _ => 0
  point := a
  mass_ok := by rcases letters a with rfl|rfl|rfl <;> simp [total]
  split_hi := by
    intro s
    rcases letters a with rfl|rfl|rfl <;> simp [dot]
  split_lo := by
    intro s
    rcases letters a with rfl|rfl|rfl <;> simp [dot]
  multiple := fun s => Nat.dvd_mul_right _ _
  positive := fun _ h v => Nat.mul_pos h v

end Ternary.Woodjay
