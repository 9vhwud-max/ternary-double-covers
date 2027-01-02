import Ternary.HyacinthPopulationFull

/-! Weighted tests on the induced graph at a window. -/
namespace Ternary.HyacinthVertex
open Cycle Lift
set_option maxHeartbeats 18390000
set_option maxRecDepth 18396

open Lower Chart FuchsiaRule
open HyacinthScale HyacinthAtom HyacinthProfile HyacinthIntegral
open HyacinthRow HyacinthPopulation
open FuchsiaTransfer (CoMarks)
open FuchsiaSelect (flag)
open GentianVolume (volume)
variable {n q m Y Z H R t a l : Nat} {v : Bool} {α : Type}
variable {g : Box n → Box n → Bool} {B C : Box n} {A : List (Box n)} {x : Window n}
def site (g : Box n → Box n → Bool) (A : List (Box n)) (x : Window n) (f : Nat → Nat) :=
  total (units A x) (fun B => f (deg g (units A x) B))

def sample (g : Box n → Box n → Bool) (A : List (Box n)) (f : Nat → Nat) :=
  census 1 1 (fun x => site g A x f)

theorem sum_test (U : List α) (d : α → Nat) :
    Additive (fun f => total U (fun b => f (d b))) := by
  intro c k f w
  induction U with
  | nil => simp
  | cons b U ih =>
    simp only [total_cons,ih]
    grind

end Ternary.HyacinthVertex
