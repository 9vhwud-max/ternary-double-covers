import Ternary.BronzejayBalanced
import Ternary.Slice

/-! Identify the surviving tag coordinates under deletion. -/
namespace Ternary.Suncrest
open Cycle Lift
set_option maxHeartbeats 7620000
set_option maxRecDepth 7626

open Rustywing (Hue)
open Amberwing (tag)
open Waterjay (coord)
open Rainjay (alt away alternatives)
open Snowjay (word)
open Marshjay (Colors)
open Chart (axis shrink restrictList restrict_double)
variable {d : Nat}

/-- Names of the surviving coordinates after deleting one site. -/
def old : {n : Nat} → Fin (n+1) → Fin n → Fin (n+1)
  | 0,_ => Fin.elim0
  | n+1,i => Fin.cases (motive:=fun _ => Fin (n+1) → Fin (n+2))
      Fin.succ (fun j => Fin.cases 0 (fun t => (old j t).succ)) i

theorem access {α : Type} (x : Word α d) (i : Fin d) : axis x i=coord x i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih x.2 j

theorem lookup {α : Type} (x : Word α (d+1)) (i : Fin (d+1)) (l : Fin d) :
    coord (shrink x i) l=coord x (old i l) := by
  induction d with
  | zero => exact Fin.elim0 l
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases l using Fin.cases with
      | zero => rfl
      | succ l => exact ih x.2 j l

theorem label (b : Box (d+1)) (i : Fin (d+1)) (l : Fin d) :
    word (shrink b i) l=word b (old i l) :=
  congrArg tag (lookup b i l)

end Ternary.Suncrest
