import Ternary.PriceTemplateBill

/-! Nonnegative initial increments stay nonnegative on an affine face. -/
namespace Ternary.PriceSample
open Cycle Lift
set_option maxHeartbeats 8610000
set_option maxRecDepth 8616

open Rustywing (Hue)
open Marshjay
open Larkjay
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Fernjay (Flat slope bend erase mirror)
open Bronzejay (Six Atlas Twice)
open TagProjection
open TagMass (total)
open TagAngle (Linear)
open BalanceCost (upper)
variable {d : Nat}
open BalanceWeight (mix faces Outside)
open BalanceMixed (Sparse)
open TagSix (Rare)
open BalanceExterior (Local)
open PriceShape (endAt fixedAt)
open PriceTemplate (low high lowerBill upperBill)
theorem step_up {M : Bits d} {f : Bits d → Nat} {x : Bits d}
    (p : Flat M f) (a : ∀ i, M i=true → x i=false)
    (h : ∀ i, M i=true → f x≤f (put x i true))
    (n : Nat) (b : n<d) :
    f (path x (shift M x) n)≤f (path x (shift M x) (n+1)) := by
  let i : Fin d := ⟨n,b⟩
  let y := path x (shift M x) n
  rw [step x (shift M x) b]
  change f y≤f (put y i (shift M x i))
  have q : y i=x i := by simp [y,i,path]
  cases u : M i
  · have z : shift M x i=y i := by simp [shift,u,q]
    rw [z,same]
    exact Nat.le_refl _
  have w : slope f i x=slope f i y := by
    apply Fernjay.independent M f p u
    intro j m
    simp [y,path,shift,Bool.eq_false_iff.mpr m]
  have t : shift M x i=true := by simp [shift,u,a i u]
  have m : put x i false=x := by rw [←a i u,same]
  have r : put y i false=y := by rw [←a i u,←q,same]
  unfold slope at w
  rw [m,r] at w
  rw [t]
  have := h i u
  omega

theorem rising {M : Bits d} {f : Bits d → Nat} {x : Bits d}
    (p : Flat M f) (a : ∀ i, M i=true → x i=false)
    (h : ∀ i, M i=true → f x≤f (put x i true)) :
    f x≤f (shift M x) := by
  have m (n : Nat) (b : n≤d) : f x≤f (path x (shift M x) n) := by
    induction n with
    | zero =>
      have e : path x (shift M x) 0=x := by funext i; simp [path]
      rw [e]
      exact Nat.le_refl _
    | succ n ih =>
      exact Nat.le_trans (ih (by omega)) (step_up p a h n b)
  have e : path x (shift M x) d=shift M x := by funext i; simp [path,i.isLt]
  rw [←show path x (shift M x) d=shift M x from e]
  exact m d (Nat.le_refl _)

end Ternary.PriceSample
