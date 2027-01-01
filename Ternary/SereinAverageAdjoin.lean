import Ternary.SereinCountRetain

/-! Adjoining an independent orthogonal row. -/
namespace Ternary.SereinAverage
open Cycle Lift
set_option maxHeartbeats 11310000
set_option maxRecDepth 11316

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
open SereinForm (V base plus form)
variable {α β : Type}
open SereinAngle (bit agree yes no)
variable {U : G k → V d} {v : V d}
open SereinEntry (Linear Free Iso Orth Frame)
variable {P : V d → G n}
open SereinTail (Probe Good)
open SereinDual (Hit)
open SereinCount (Allowed Keep mass kept lost)
def adv (U : G k → V d) (v : V d) (b : G (k+1)) :=
  if b.1 then plus v (U b.2) else U b.2

theorem bridge (z x y : V d) :
    plus (plus z x) y=plus z (plus x y) ∧
    plus x (plus z y)=plus z (plus x y) ∧
    plus (plus z x) (plus z y)=plus x y := by
  have r (a b c : G d) : op b (op a c)=op a (op b c) := by
    rw [←Lapwing.assoc,Lapwing.sym b a,Lapwing.assoc]
  have s (a b c : G d) : op (op a b) (op a c)=op b c := by
    rw [←Lapwing.assoc,Lapwing.sym a b,Lapwing.undo]
  simp only [plus,Prod.mk.injEq]
  exact ⟨⟨Lapwing.assoc _ _ _,Lapwing.assoc _ _ _⟩,⟨r _ _ _,r _ _ _⟩,s _ _ _,s _ _ _⟩

theorem linear (t : Linear U) : Linear (adv U v) := by
  refine ⟨t.1,?_⟩
  rintro ⟨a,b⟩ ⟨c,e⟩
  obtain ⟨h,i,j⟩ := bridge v (U b) (U e)
  cases a <;> cases c <;> simp [adv,op,t.2,h,i,j]

theorem free (t : Free U) (a : Allowed U v) : Free (adv U v) := by
  rintro ⟨b,c⟩ e
  cases b
  · exact congrArg (fun z => (false,z)) (t c e)
  exact False.elim (a.2 ⟨c,SereinForm.cancel.mp e⟩)

end Ternary.SereinAverage
