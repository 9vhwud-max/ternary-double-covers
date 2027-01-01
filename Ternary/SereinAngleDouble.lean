import Ternary.SereinAngleFlip

/-! A two-way averaging identity with matching constant terms. -/
namespace Ternary.SereinAngle
open Cycle Lift
set_option maxHeartbeats 11250000
set_option maxRecDepth 11256

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
open SereinForm (V base plus form)
variable {α β : Type}
theorem balance (A : List α) (B : List β) (w F : α → Nat) (G : β → Nat)
    (q : α → β → Nat)
    (left : ∀ a, 2*total B (q a)=w a*B.length+F a)
    (right : ∀ b, 2*total A (fun a => q a b)=total A w+G b) :
    total A F=total B G := by
  have h := congrArg (fun z => 2*z) (flip_sum A B q)
  change 2*total A (fun a => total B (q a))=
    2*total B (fun b => total A (fun a => q a b)) at h
  rw [←total_scale,←total_scale] at h
  simp only [left,right] at h
  rw [total_plus,total_plus,total_const] at h
  have p : total A (fun a => w a*B.length)=total A w*B.length := by
    rw [Nat.mul_comm (total A w),←total_scale]
    exact agree _ _ _ fun a => Nat.mul_comm _ _
  rw [p] at h
  omega

theorem move (L : List α) (R : List β) (w : α → Nat) (f : α → β → Nat) :
    total L (fun x => w x*total R (f x))=
    total R (fun y => total L (fun x => w x*f x y)) := by
  simp only [←total_scale]
  exact flip_sum L R (fun x y => w x*f x y)

end Ternary.SereinAngle
