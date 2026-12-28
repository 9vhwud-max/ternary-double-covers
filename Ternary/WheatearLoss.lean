import Ternary.WheatearLocate

/-! Count savings on both sides of a cut without double counting. -/
namespace Ternary.Wheatear
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Woodcock

open MintDual Waxwing

/-- A loss at one child, as well as the star rebate, can be
subtracted from the scalar estimate simultaneously. -/
theorem account (p : Twice L) (s : L.length=13)
    (i : Fin (d+1)) (u v : Fin 3) (D : Nat)
    (l : 16*CometCore.weight (restrictList L i u)+D≤2^d*peak (restrictList L i u).length) :
    16*CometCore.weight L+16*rebate (bucket L i (.omitOne v))+D≤
      2^d*(basic (total L (HaloAxis.flag i))+
        outlay (fun j => (restrictList L i j).length)+16*(hue L i v).length) := by
  have r := Shearwater.partial_even p
  have e := NovaCover.lengths L i
  rw [LimeProfile.singles] at e
  obtain ⟨_,j,_⟩ := Nova.profile _ _ _ _ _ (LimeProfile.balance L i) e (classLength L i)
  have b := price r i v
  have g : census 1 1 (fun t => bit L (KiteFace.star i t))≤NovaCover.free L i :=
    census_mono 1 1 (fun t => (NovaCover.range L (KiteFace.star i t)).1)
  have a := Nova.rate d (LimeFree.evenSingles r i) (by rw [LimeProfile.singles];omega)
  rw [LimeProfile.singles] at a
  have q := children (all_prices d) p (by omega) i
  have k := LimeHue.splitWeight L i
  simp only [KiteFace.star,sum3] at k g
  simp only [outlay,sum3,Nat.mul_add,Nat.mul_left_comm (2^d) 16]
  have := q 0;have := q 1;have := q 2
  rcases show u=0 ∨ u=1 ∨ u=2 by omega with rfl|rfl|rfl <;> omega

def loss (C : List (Box d)) := 2^d*peak C.length-16*CometCore.weight C

theorem losses (p : Twice A) (s : A.length≤13) :
    16*CometCore.weight A+loss A=2^d*peak A.length := by
  have := all_prices d _ p s
  unfold loss;omega

theorem outside (p : Twice A) (s : A.length≤9) (h : ¬Panel A) :
    2^d*peak A.length≤loss A+2^d*lowerPeak A.length := by
  have := losses p (by omega)
  have := small_gap (Shearwater.partial_even p) s h
  have := NovaCover.dominates A
  omega

end Ternary.Wheatear
