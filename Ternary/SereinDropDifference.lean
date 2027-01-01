import Ternary.SereinDropDelete

/-! The reading at each letter is the dot product with an allowed difference. -/
namespace Ternary.SereinDrop
open Cycle Lift
set_option maxHeartbeats 11410000
set_option maxRecDepth 11416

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
open SereinClean (Family Valid rating)
open SereinTable (rows)
def step (c : Col k) (x : Fin 3) := op (lhs c x) (rhs c x)

theorem local_read (c : Col k) (x : Fin 3) (b : G k) :
    SereinPair.read x (dot b c.1) (dot b c.2)=dot b (step c x) := by
  have h : x=0 ∨ x=1 ∨ x=2 := by omega
  rcases h with rfl | rfl | rfl <;>
    simp [SereinPair.read,step,lhs,rhs,SereinWord.add,SereinWord.rightZero]

theorem first (T : Data k (d+1)) (x : Point (d+1)) (b : G k) :
    projected T x b=(dot b (step T.1 x.1),projected T.2 x.2 b) := by
  exact Prod.ext (local_read T.1 x.1 b) rfl

end Ternary.SereinDrop
