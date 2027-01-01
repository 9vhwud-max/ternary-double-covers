import Ternary.SereinAngleDouble

/-! Orthogonality counts of Boolean rows with a prescribed weight. -/
namespace Ternary.SereinSlice
open Cycle Lift
set_option maxHeartbeats 11260000
set_option maxRecDepth 11266

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
open SereinForm (V base plus form)
variable {α β : Type}
open SereinAngle (bit agree yes no)
def Vanish (f : G k → Bool) := ∀ x, f x=false

theorem delta (b : G k) : total (group k) (fun x => bit (x=b))=1 := by
  have u : (fun x => bit (x=b))=(fun x => atom (op x b)) := by
    funext x
    simp [atom_eq,bit,SereinWord.cancel]
  rw [u,shift_sum,atom_sum]

theorem one (f : G k → Bool) (a : Nat)
    (p : ∀ x y, f (op x y)=(f x ^^ f y)) :
    2*total (group k) (fun x => a*bit (f x=false))=
    a*(group k).length+2^k*(a*bit (Vanish f)) := by
  by_cases u : Vanish f
  · have h := yes u
    rw [h]
    unfold Vanish at u
    simp [u,bit,total_const,group_size,Nat.mul_comm,Nat.two_mul]
  have t : ∃ y, f y=true := by
    apply Classical.byContradiction
    intro z
    apply u
    intro y
    cases e : f y with
    | false => rfl
    | true => exact False.elim (z ⟨y,e⟩)
  obtain ⟨y,q⟩ := t
  have h := SereinAngle.toggle (group k) (fun _ => a) (fun x => op x y) f
    (fun g => shift_sum g y) (fun _ => rfl) (fun z => by rw [p,q]; simp)
  rw [h,total_const,no u,Nat.mul_zero,Nat.mul_zero,Nat.add_zero]

end Ternary.SereinSlice
