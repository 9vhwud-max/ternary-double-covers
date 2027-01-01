import Ternary.SorrelRareCutoff

/-! A unit charge for a box with too many singleton directions. -/
namespace Ternary.SorrelBroad
open Cycle Lift
set_option maxHeartbeats 15140000
set_option maxRecDepth 15146

variable {α ι : Type} {n m j k r : Nat} {a b : Rat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter)
open SorrelRestrict (third thirds)
open SorrelStep (leak)
open SorrelError (Face count)
open SorrelUnion (singletons vol span)
open SorrelVolume (tail low)
open SorrelOpener (stages band)
variable {A : List (Box n)}
open SorrelProfile (avg)
open SorrelVisual (patch)
open SorrelExtreme (bad charge)
open SorrelCore (Safe)
open SorrelSparse (toll Preserves)

open SorrelRank (loose singles relabel covers)
variable {x : Face n} {u v : Box n}
open SorrelCounted (poor checkBox)
open SorrelPanel (half halves)
open SorrelUnion (thin)
open SorrelMany (energy priceTag)
open SorrelRare (LowCost)
def heavy (A : List (Box n)) (m : Nat) (y : Point n) :=
  ((2:Rat)^m)⁻¹*energy A y

theorem positive (A : List (Box n)) (m : Nat) (y : Point n) :
    0≤heavy A m y :=
  Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by decide))))
    (SorrelSum.nonneg (fun b _ =>
      Rat.mul_nonneg (Rat.pow_nonneg (by decide)) Rat.natCast_nonneg))

theorem small {y : Point n} (q : heavy A m y<1) (s : u∈A) (p : hit u y=1) :
    singles u<m := by
  have v := SorrelCore.entry s (f:=fun b => priceTag b y)
    (fun b => Rat.mul_nonneg (Rat.pow_nonneg (by decide)) Rat.natCast_nonneg)
  have g : priceTag u y=2^singles u := by simp [priceTag,p]
  rw [g] at v
  change (2:Rat)^singles u≤energy A y at v
  unfold heavy at q
  have t := Rat.pow_pos (n:=m) (by decide : (0:Rat)<2)
  have h := Rat.mul_lt_mul_of_pos_left q t
  rw [←Rat.mul_assoc,cancelInv t,Rat.one_mul,Rat.mul_one] at h
  by_cases l : m≤singles u
  · have := pMono (a:=(2:Rat)) (by decide) l
    grind
  omega

end Ternary.SorrelBroad
