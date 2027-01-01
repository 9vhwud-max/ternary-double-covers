import Ternary.SereinCleanNext

/-! The empty frame and its exact rating. -/
namespace Ternary.SereinOrth
open Cycle Lift
set_option maxHeartbeats 11350000
set_option maxRecDepth 11356

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
open SereinForm (V base plus form)
variable {α β : Type}
open SereinAngle (bit agree yes no)
variable {r : Nat}
open SereinEntry (Linear Free Iso Orth Frame)
variable {U : G k → V (n+1)} {P : V (n+1) → G n}
open SereinTail (Probe Good)
open SereinDual (Hit)
open SereinCount (Allowed Keep mass kept lost)
open SereinAverage (adv)
open SereinBalance (gain room)
open SereinClean (Family Valid rating)
def prod (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | j+1 => prod f j*f (j+1)

def empty (d : Nat) : G 0 → V d := fun _ => base d

inductive Rows (d : Nat) : {k : Nat} → (G k → V d) → Prop where
  | start : Rows d (empty d)
  | more {k : Nat} {U : G k → V d} (v : V d) : Rows d U → Rows d (adv U v)

theorem initial (d : Nat) : Frame (empty d) := by
  refine ⟨⟨rfl,fun _ _ => ?_⟩,fun _ _ => rfl,fun _ _ => ?_⟩
  · exact (SereinForm.addSelf _).symm
  exact SereinForm.alt _

theorem perfect (F : Family n) : rating F (empty (n+1))=(n+1)*3^n := by
  have h (i : Fin (n+1)) (x : Point n) : Good (F i x) (empty (n+1)) :=
    fun _ _ => rfl
  simp only [rating,yes (h _ _),total_const,grid_size,Nat.one_mul,sumI_const]

end Ternary.SereinOrth
