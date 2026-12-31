import Ternary.LimejayLower

/-! Positive letter weights with at most one saturated coordinate. -/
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

structure Bias where
  w : Hue → Nat
  M : Nat
  pivot : Hue
  sum : w 0 + w 1 + w 2=M
  pos : ∀ a, 0<w a
  cap : ∀ a, 2*w a≤M
  tied : ∀ a, 2*w a=M → a=pivot

def residue (p : Bias) (a : Hue) : Nat := p.M-2*p.w a

def tilt (p : Bias) (a : Hue) : Int := p.w a

def price (p : Bias) : Side → Nat
  | .one a => 2*p.w a
  | .omitOne a => residue p a

def floorPrice (p : Bias) : Side → Nat
  | .one _ => 0
  | .omitOne _ => p.M

theorem letters (a : Hue) : a=0 ∨ a=1 ∨ a=2 := by revert a; decide

theorem residue_sum (p : Bias) : residue p 0+residue p 1+residue p 2=p.M := by
  have s := p.sum
  have u := p.cap 0
  have v := p.cap 1
  have w := p.cap 2
  unfold residue
  omega

theorem tilt_mass (p : Bias) : total (tilt p)=(p.M : Int) := by
  unfold total tilt
  rw [←Int.natCast_add,←Int.natCast_add,p.sum]

theorem split (p : Bias) (s : Side) :
    (price p s : Int)=dot (tilt p) s+sign s*tilt p (tag s) ∧
    (floorPrice p s : Int)=dot (tilt p) s-sign s*tilt p (tag s) := by
  have t := p.sum
  have h := p.cap (tag s)
  cases s <;> rename_i a <;> rcases letters a with rfl|rfl|rfl <;>
    simp [price,floorPrice,dot,tilt,sign,tag,residue,Side.hit] at * <;> omega

end Ternary.Woodjay
