import Ternary.PoppySignLink

/-! Multiply one factor per test at a rational parameter. -/
namespace Ternary.PoppyProduct
open Cycle Lift
set_option maxHeartbeats 22680000
set_option maxRecDepth 22686

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyRead PeonySafe PeonyOrigin PeonyExtend PeonyMaximal PeonySplit
open PeonyTop PeonyCap PeonyWings PeonyGatepost PeonyRight PeonyHeld
open PeonyCode PeonySale PeonyBills PeonyTwo PeonyOverall
variable {D E F : List (Entry α)} {a b c d e f : Entry α}
open PetuniaGlobal PetuniaAngle PetuniaSign PetuniaSides PetuniaMain
open SorrelSum (tot)
open SorrelProduct (prodQ)
open SorrelOrder (pAdd)
variable {z₀ z₁ z₂ u v w : Rat} {C : List (α → Bool)}
open PoppySign
def wt (u : Rat) (P : List (α → Bool)) (x : α) :=
  prodQ P (fun q => 1+u*sgn (q x))

def volume (u : Rat) (X : List α) (P : List (α → Bool)) := tot X (wt u P)

theorem nil (u : Rat) (x : α) : wt u [] x=1 := rfl
theorem step (u : Rat) (p : α → Bool) (P : List (α → Bool)) (x : α) :
    wt u (p::P) x=(1+u*sgn (p x))*wt u P x := rfl

theorem append (u : Rat) (P Q : List (α → Bool)) (x : α) :
    wt u (P++Q) x=wt u P x*wt u Q x := by
  induction P with
  | nil => rw [List.nil_append,nil,Rat.one_mul]
  | cons p P ih => rw [List.cons_append,step,step,ih,Rat.mul_assoc]

end Ternary.PoppyProduct
