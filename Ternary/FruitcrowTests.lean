import Ternary.FruitcrowCap

/-! Every prescribed letter projection has to pay for itself, even for a mere union. -/
namespace Ternary.Fruitcrow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}

variable {U : List (List (Box d))}

def Filled (U : List (List (Box d))) :=
  (∀ C∈U, Panel C) ∧ ∀ w, 1≤total U (fun C => firstBit C w)

theorem sum_groups (U : List (List (Box d))) (z : Pattern d) :
    sumAt z (fun w => total U (fun C => firstBit C w))=
      total U (fun C => sumAt z (firstBit C)) := by
  induction U with
  | nil =>
    change sumAt z (fun _ => 0)=0
    rw [sum_unit,Nat.mul_zero]
  | cons C U ih =>
    simp only [total_cons,sum_plus,ih]

theorem price (h : Filled U) (z : Pattern d) :
    sizeAt z ≤ total U (fun C => cap (shape C) z) := by
  have v := sum_mono z (f:=fun _ => 1) h.2
  rw [sum_unit,Nat.mul_one,sum_groups] at v
  exact Nat.le_trans v (total_le U _ _ (fun C m => bound (fitting (h.1 C m)) z))

theorem exclusive_or (h : Drongo.WholeCube U) : Filled U := by
  refine ⟨h.1,fun w => ?_⟩
  have e := congrFun h.2 w
  change total U (fun C => firstBit C w)%2=1 at e
  omega

end Ternary.Fruitcrow
