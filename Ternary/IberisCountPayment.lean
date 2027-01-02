import Ternary.IberisEnergyTotal

/-! Charge one irregular owner without summing over partners. -/
namespace Ternary.IberisCount
open Cycle Lift
set_option maxHeartbeats 18800000
set_option maxRecDepth 18806

open Lower Chart FuchsiaRule FuchsiaSpread
open GentianHead (degree)
open GentianEdge (sid)
open GentianEnergy (gap energy)
open GentianVariance (singles all_sides variance)
open GentianVolume (volume vol_add)
open FuchsiaSelect (flag)
variable {n h R L : Nat} {B C : Box n} {A : List (Box n)} {x : Window n}
open IberisStars
open IberisDrift
open IberisEnergy
def Typical (L : Nat) (A : List (Box n)) (x : Window n) :=
  ∀ B∈A, vol x B=1 → energy true B x≤L^2

theorem payment (A : List (Box n)) (L : Nat) (x : Window n) :
    L^2*flag (¬Typical L A x)≤pooled A x := by
  unfold flag
  split
  next p =>
    rw [Nat.mul_one]
    apply Nat.le_of_not_gt
    intro w
    apply p
    intro B u b
    have i := FuchsiaLocal.part (atSite x) u
    change atSite x B≤pooled A x at i
    rw [atSite,marked,ite_eq_left b,Nat.one_mul] at i
    omega
  next => simp

end Ternary.IberisCount
