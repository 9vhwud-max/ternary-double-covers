import Ternary.SereinFormBinary

/-! Nondegeneracy and invariance of finite summation. -/
namespace Ternary.SereinForm
open Cycle Lift
set_option maxHeartbeats 11240000
set_option maxRecDepth 11246

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
theorem addBase (x : V d) : plus x (base d)=x := by
  simp [plus,base,Lapwing.nil_right]

theorem addSelf (x : V d) : plus x x=base d := by
  simp [plus,base,SereinWord.self]

theorem cancel {x y : V d} : plus x y=base d ↔ x=y := by
  simp [plus,base,SereinWord.cancel,Prod.ext_iff]

theorem detect {x : V d} (a : x≠base d) : ∃ v, form v x=true := by
  by_cases b : x.1=zeroG d
  · have t : x.2≠zeroG d := fun u => a (Prod.ext b u)
    obtain ⟨v,p⟩ := SereinWord.detector t
    exact ⟨(v,zeroG d),by simp [form,SereinWord.comm v x.2,p,SereinWord.leftZero]⟩
  obtain ⟨v,p⟩ := SereinWord.detector b
  exact ⟨(zeroG d,v),by simp [form,SereinWord.comm v x.1,p,SereinWord.leftZero]⟩

theorem translate (f : V d → Nat) (u : V d) :
    total (columns d) (fun x => f (plus x u))=total (columns d) f := by
  rw [columns,cross_sum,cross_sum]
  have h (x : G d) :
      total (group d) (fun y => f (plus (x,y) u))=
      total (group d) (fun y => f (op x u.1,y)) :=
    shift_sum (fun y => f (op x u.1,y)) u.2
  simp only [h]
  exact shift_sum (fun x => total (group d) fun y => f (x,y)) u.1

end Ternary.SereinForm
