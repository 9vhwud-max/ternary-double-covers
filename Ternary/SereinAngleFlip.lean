import Ternary.SereinFormTranslations

/-! Weighted bit counts and a pairing cancellation. -/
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
noncomputable def bit (P : Prop) : Nat := if P then 1 else 0

theorem yes {P : Prop} (h : P) : bit P=1 := by simp [bit,h]
theorem no {P : Prop} (h : ¬ P) : bit P=0 := by simp [bit,h]
theorem bitZero {P : Prop} : bit P=0 ↔ ¬P := by simp [bit]

theorem agree (L : List α) (f g : α → Nat) (h : ∀ a, f a=g a) :
    total L f=total L g := congrArg (total L) (funext h)

theorem toggle (L : List α) (w : α → Nat) (t : α → α) (f : α → Bool)
    (a : ∀ g : α → Nat, total L (fun x => g (t x))=total L g)
    (b : ∀ x, w (t x)=w x) (e : ∀ x, f (t x)=(!f x)) :
    2*total L (fun x => w x*bit (f x=false))=total L w := by
  let h := fun x => w x*bit (f x=false)
  change 2*total L h=_
  calc
    _ = total L h+total L (fun x => h (t x)) := by rw [a,Nat.two_mul]
    _ = total L w := by
      rw [←total_plus]
      apply agree
      intro x
      unfold h
      rw [b,e]
      cases f x <;> simp [bit]

end Ternary.SereinAngle
