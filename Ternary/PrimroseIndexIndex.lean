import Ternary.PrimroseIndexHeight

/-! Turn the distinguished positions into a list of tests. -/
namespace Ternary.PrimroseIndex
open Cycle Lift
set_option maxHeartbeats 23470000
set_option maxRecDepth 23476

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
open PrimroseCover PrimroseGap PrimroseLevel PrimroseHalf PrimroseGuard
open NerineTransfer NerineJoin
variable {B : α → Box d} {c : Col α} {t : Fin 3}
open PrimroseRead
def pick : {d : Nat} → (α → Box d) → Point d → List (α → Bool)
  | 0,_,_ => []
  | _+1,B,x =>
    let P := pick (fun z => (B z).2) x.2
    if x.1=2 then (fun z => accepts (B z).1 2)::P else P

theorem size (B : α → Box d) (x : Point d) : (pick B x).length=depth x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [pick,depth]
    split <;> simp only [List.length_cons,ih,Nat.add_zero]

end Ternary.PrimroseIndex
