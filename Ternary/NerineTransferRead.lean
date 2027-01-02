import Ternary.NerineConsequenceAffine

/-! Encode genuine side acceptance using a Boolean equality. -/
namespace Ternary.NerineTransfer
open Cycle Lift
set_option maxHeartbeats 21200000
set_option maxRecDepth 21206

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineSift NerineCouple NerineStable NerineCells NerineCommon
variable {C D : List (Col α)} {c : Col α} {d : Nat}
open NerineRail
open NerineTwo
open NerineWide
open NerineJoin
open NerinePrice
open NerineTrace
open NerineExtent
open NerineConsequence NemesiaLabel
def accepts (s : Side) (a : Fin 3) := s.hit a == 1

def table : {d : Nat} → (α → Box d) → List (Col α)
  | 0,_ => []
  | _+1,B => (fun t x => accepts (B x).1 t)::table (fun x => (B x).2)

theorem table_size (B : α → Box d) : (table B).length=d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [table,List.length_cons,ih]

end Ternary.NerineTransfer
